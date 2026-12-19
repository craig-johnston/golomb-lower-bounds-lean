import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227614 : CertTree := (.conflictDup 3 6 7 9)
theorem t227614_ok : checkTreeNode 11 72 16 [3,1,13,8,10,2,7,15,5,6] [] [] t227614 = true := by
  decide +kernel
def t227613 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227613_ok : checkTreeNode 11 72 16 [3,1,13,8,10,2,7,0,5,6] [15] [] t227613 = true := by
  decide +kernel
def t227612 : CertTree := (.conflictDup 1 5 6 10)
theorem t227612_ok : checkTreeNode 11 72 16 [3,1,15,10,6,2,11,9,5,7] [] [] t227612 = true := by
  decide +kernel
def t227611 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227611_ok : checkTreeNode 11 72 16 [3,1,0,10,6,2,11,9,5,7] [15] [] t227611 = true := by
  decide +kernel
def t224163 : CertTree := (.conflictDup 0 3 7 10)
theorem t224163_ok : checkTreeNode 11 72 15 [3,1,14,9,8,2,13,7,5,6] [] [] t224163 = true := by
  decide +kernel
def t224162 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224162_ok : checkTreeNode 11 72 15 [3,1,0,9,8,2,13,7,5,6] [14] [] t224162 = true := by
  decide +kernel
def t224161 : CertTree := (.branch false t227613 [(7,t227614)])
theorem t224161_ok : checkTreeNode 11 72 15 [3,1,13,8,10,2,7,0,5,6] [] [] t224161 = true := by
  dsimp only [t224161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227613_ok,t227614_ok]
  decide +kernel
def t224160 : CertTree := (.conflictDup 0 3 7 9)
theorem t224160_ok : checkTreeNode 11 72 15 [3,1,14,8,7,2,10,13,5,6] [] [] t224160 = true := by
  decide +kernel
def t224159 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224159_ok : checkTreeNode 11 72 15 [3,1,0,8,7,2,10,13,5,6] [14] [] t224159 = true := by
  decide +kernel
def t224158 : CertTree := (.branch false t227611 [(2,t227612)])
theorem t224158_ok : checkTreeNode 11 72 15 [3,1,0,10,6,2,11,9,5,7] [] [] t224158 = true := by
  dsimp only [t224158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227611_ok,t227612_ok]
  decide +kernel
def t216044 : CertTree := (.branch false t224162 [(2,t224163)])
theorem t216044_ok : checkTreeNode 11 72 14 [3,1,0,9,8,2,13,7,5,6] [] [] t216044 = true := by
  dsimp only [t216044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224162_ok,t224163_ok]
  decide +kernel
def t216043 : CertTree := (.conflictDup 0 3 3 5)
theorem t216043_ok : checkTreeNode 11 72 14 [3,1,13,9,8,2,0,7,5,6] [] [] t216043 = true := by
  decide +kernel
def t216042 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t216042_ok : checkTreeNode 11 72 14 [3,1,0,9,8,2,0,7,5,6] [13] [] t216042 = true := by
  decide +kernel
def t216041 : CertTree := (.conflictDup 3 5 6 8)
theorem t216041_ok : checkTreeNode 11 72 14 [3,1,0,12,8,2,7,13,5,6] [] [] t216041 = true := by
  decide +kernel
def t216040 : CertTree := (.conflictDup 0 3 4 7)
theorem t216040_ok : checkTreeNode 11 72 14 [3,1,13,12,8,2,7,0,5,6] [] [] t216040 = true := by
  decide +kernel
def t216039 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216039_ok : checkTreeNode 11 72 14 [3,1,0,12,8,2,7,0,5,6] [13] [] t216039 = true := by
  decide +kernel
def t216038 : CertTree := (.conflictDup 3 5 7 9)
theorem t216038_ok : checkTreeNode 11 72 14 [3,1,0,8,10,2,7,13,5,6] [] [] t216038 = true := by
  decide +kernel
def t216037 : CertTree := (.advance 1 3 t224161)
theorem t216037_ok : checkTreeNode 11 72 14 [3,1,13,8,10,2,7,0,5,6] [] [] t216037 = true := by
  dsimp only [t216037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224161_ok]
  decide +kernel
def t216036 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216036_ok : checkTreeNode 11 72 14 [3,1,0,8,10,2,7,0,5,6] [13] [] t216036 = true := by
  decide +kernel
def t216035 : CertTree := (.conflictDup 3 6 6 8)
theorem t216035_ok : checkTreeNode 11 72 14 [3,1,0,12,7,2,8,13,5,6] [] [] t216035 = true := by
  decide +kernel
def t216034 : CertTree := (.conflictDup 0 3 4 7)
theorem t216034_ok : checkTreeNode 11 72 14 [3,1,13,12,7,2,8,0,5,6] [] [] t216034 = true := by
  decide +kernel
def t216033 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216033_ok : checkTreeNode 11 72 14 [3,1,0,12,7,2,8,0,5,6] [13] [] t216033 = true := by
  decide +kernel
def t216032 : CertTree := (.branch false t224159 [(2,t224160)])
theorem t216032_ok : checkTreeNode 11 72 14 [3,1,0,8,7,2,10,13,5,6] [] [] t216032 = true := by
  dsimp only [t216032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224159_ok,t224160_ok]
  decide +kernel
def t216031 : CertTree := (.conflictDup 0 3 3 6)
theorem t216031_ok : checkTreeNode 11 72 14 [3,1,13,8,7,2,10,0,5,6] [] [] t216031 = true := by
  decide +kernel
def t216030 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216030_ok : checkTreeNode 11 72 14 [3,1,0,8,7,2,10,0,5,6] [13] [] t216030 = true := by
  decide +kernel
def t216029 : CertTree := (.conflictDup 3 6 6 8)
theorem t216029_ok : checkTreeNode 11 72 14 [3,1,0,9,8,2,13,6,5,7] [] [] t216029 = true := by
  decide +kernel
def t216028 : CertTree := (.conflictDup 0 3 3 5)
theorem t216028_ok : checkTreeNode 11 72 14 [3,1,13,9,8,2,0,6,5,7] [] [] t216028 = true := by
  decide +kernel
def t216027 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t216027_ok : checkTreeNode 11 72 14 [3,1,0,9,8,2,0,6,5,7] [13] [] t216027 = true := by
  decide +kernel
def t216026 : CertTree := (.conflictDup 3 5 6 8)
theorem t216026_ok : checkTreeNode 11 72 14 [3,1,0,10,9,2,6,13,5,7] [] [] t216026 = true := by
  decide +kernel
def t216025 : CertTree := (.conflictDup 0 3 4 7)
theorem t216025_ok : checkTreeNode 11 72 14 [3,1,13,10,9,2,6,0,5,7] [] [] t216025 = true := by
  decide +kernel
def t216024 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216024_ok : checkTreeNode 11 72 14 [3,1,0,10,9,2,6,0,5,7] [13] [] t216024 = true := by
  decide +kernel
def t216023 : CertTree := (.conflictDup 2 4 6 8)
theorem t216023_ok : checkTreeNode 11 72 14 [3,1,10,9,0,2,6,13,5,7] [] [] t216023 = true := by
  decide +kernel
def t216022 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216022_ok : checkTreeNode 11 72 14 [3,1,10,9,13,2,6,0,5,7] [] [] t216022 = true := by
  decide +kernel
def t216021 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216021_ok : checkTreeNode 11 72 14 [3,1,10,9,0,2,6,0,5,7] [13] [] t216021 = true := by
  decide +kernel
def t216020 : CertTree := (.advance 7 9 t224158)
theorem t216020_ok : checkTreeNode 11 72 14 [3,1,0,10,6,2,11,9,5,7] [] [] t216020 = true := by
  dsimp only [t216020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224158_ok]
  decide +kernel
def t216019 : CertTree := (.conflictDup 3 6 7 9)
theorem t216019_ok : checkTreeNode 11 72 14 [3,1,0,10,6,2,9,13,5,7] [] [] t216019 = true := by
  decide +kernel
def t216018 : CertTree := (.conflictDup 0 3 4 7)
theorem t216018_ok : checkTreeNode 11 72 14 [3,1,13,10,6,2,9,0,5,7] [] [] t216018 = true := by
  decide +kernel
def t216017 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216017_ok : checkTreeNode 11 72 14 [3,1,0,10,6,2,9,0,5,7] [13] [] t216017 = true := by
  decide +kernel
def t216016 : CertTree := (.conflictDup 3 7 7 10)
theorem t216016_ok : checkTreeNode 11 72 14 [3,1,0,6,9,2,8,13,5,7] [] [] t216016 = true := by
  decide +kernel
def t216015 : CertTree := (.conflictDup 2 4 4 7)
theorem t216015_ok : checkTreeNode 11 72 14 [3,1,13,6,9,2,8,0,5,7] [] [] t216015 = true := by
  decide +kernel
def t216014 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216014_ok : checkTreeNode 11 72 14 [3,1,0,6,9,2,8,0,5,7] [13] [] t216014 = true := by
  decide +kernel
def t199528 : CertTree := (.branch false t216042 [(2,t216043),(6,t216044)])
theorem t199528_ok : checkTreeNode 11 72 13 [3,1,0,9,8,2,0,7,5,6] [] [] t199528 = true := by
  dsimp only [t199528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216042_ok,t216043_ok,t216044_ok]
  decide +kernel
def t199527 : CertTree := (.conflictDup 4 7 7 9)
theorem t199527_ok : checkTreeNode 11 72 13 [3,1,0,0,8,2,7,12,5,6] [] [] t199527 = true := by
  decide +kernel
def t199526 : CertTree := (.branch false t216039 [(2,t216040),(7,t216041)])
theorem t199526_ok : checkTreeNode 11 72 13 [3,1,0,12,8,2,7,0,5,6] [] [] t199526 = true := by
  dsimp only [t199526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216039_ok,t216040_ok,t216041_ok]
  decide +kernel
def t199525 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t199525_ok : checkTreeNode 11 72 13 [3,1,12,0,8,2,7,0,5,6] [] [] t199525 = true := by
  decide +kernel
def t199524 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t199524_ok : checkTreeNode 11 72 13 [3,1,0,0,8,2,7,0,5,6] [12] [] t199524 = true := by
  decide +kernel
def t199523 : CertTree := (.conflictDup 4 7 7 10)
theorem t199523_ok : checkTreeNode 11 72 13 [3,1,0,8,12,2,7,10,5,6] [] [] t199523 = true := by
  decide +kernel
def t199522 : CertTree := (.conflictDup 1 4 7 10)
theorem t199522_ok : checkTreeNode 11 72 13 [3,1,12,8,0,2,7,10,5,6] [] [] t199522 = true := by
  decide +kernel
def t199521 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199521_ok : checkTreeNode 11 72 13 [3,1,0,8,0,2,7,10,5,6] [12] [] t199521 = true := by
  decide +kernel
def t199520 : CertTree := (.branch false t216036 [(2,t216037),(7,t216038)])
theorem t199520_ok : checkTreeNode 11 72 13 [3,1,0,8,10,2,7,0,5,6] [] [] t199520 = true := by
  dsimp only [t199520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216036_ok,t216037_ok,t216038_ok]
  decide +kernel
def t199519 : CertTree := (.conflictDup 4 7 7 9)
theorem t199519_ok : checkTreeNode 11 72 13 [3,1,0,0,7,2,8,12,5,6] [] [] t199519 = true := by
  decide +kernel
def t199518 : CertTree := (.branch false t216033 [(2,t216034),(7,t216035)])
theorem t199518_ok : checkTreeNode 11 72 13 [3,1,0,12,7,2,8,0,5,6] [] [] t199518 = true := by
  dsimp only [t199518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216033_ok,t216034_ok,t216035_ok]
  decide +kernel
def t199517 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t199517_ok : checkTreeNode 11 72 13 [3,1,12,0,7,2,8,0,5,6] [] [] t199517 = true := by
  decide +kernel
def t199516 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t199516_ok : checkTreeNode 11 72 13 [3,1,0,0,7,2,8,0,5,6] [12] [] t199516 = true := by
  decide +kernel
def t199515 : CertTree := (.branch false t216030 [(2,t216031),(7,t216032)])
theorem t199515_ok : checkTreeNode 11 72 13 [3,1,0,8,7,2,10,0,5,6] [] [] t199515 = true := by
  dsimp only [t199515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216030_ok,t216031_ok,t216032_ok]
  decide +kernel
def t199514 : CertTree := (.conflictDup 4 6 7 9)
theorem t199514_ok : checkTreeNode 11 72 13 [3,1,0,7,12,2,8,9,5,6] [] [] t199514 = true := by
  decide +kernel
def t199513 : CertTree := (.conflictDup 1 4 7 10)
theorem t199513_ok : checkTreeNode 11 72 13 [3,1,12,7,0,2,8,9,5,6] [] [] t199513 = true := by
  decide +kernel
def t199512 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199512_ok : checkTreeNode 11 72 13 [3,1,0,7,0,2,8,9,5,6] [12] [] t199512 = true := by
  decide +kernel
def t199511 : CertTree := (.conflictDup 5 7 7 9)
theorem t199511_ok : checkTreeNode 11 72 13 [3,1,0,7,8,2,12,9,5,6] [] [] t199511 = true := by
  decide +kernel
def t199510 : CertTree := (.conflictDup 1 4 7 10)
theorem t199510_ok : checkTreeNode 11 72 13 [3,1,12,7,8,2,0,9,5,6] [] [] t199510 = true := by
  decide +kernel
def t199509 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199509_ok : checkTreeNode 11 72 13 [3,1,0,7,8,2,0,9,5,6] [12] [] t199509 = true := by
  decide +kernel
def t199508 : CertTree := (.branch false t216027 [(2,t216028),(6,t216029)])
theorem t199508_ok : checkTreeNode 11 72 13 [3,1,0,9,8,2,0,6,5,7] [] [] t199508 = true := by
  dsimp only [t199508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216027_ok,t216028_ok,t216029_ok]
  decide +kernel
def t199507 : CertTree := (.branch false t216024 [(2,t216025),(7,t216026)])
theorem t199507_ok : checkTreeNode 11 72 13 [3,1,0,10,9,2,6,0,5,7] [] [] t199507 = true := by
  dsimp only [t199507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216024_ok,t216025_ok,t216026_ok]
  decide +kernel
def t199506 : CertTree := (.branch false t216021 [(4,t216022),(7,t216023)])
theorem t199506_ok : checkTreeNode 11 72 13 [3,1,10,9,0,2,6,0,5,7] [] [] t199506 = true := by
  dsimp only [t199506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216021_ok,t216022_ok,t216023_ok]
  decide +kernel
def t199505 : CertTree := (.advance 5 7 t216020)
theorem t199505_ok : checkTreeNode 11 72 13 [3,1,0,10,6,2,11,9,5,7] [] [] t199505 = true := by
  dsimp only [t199505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216020_ok]
  decide +kernel
def t199504 : CertTree := (.branch false t216017 [(2,t216018),(7,t216019)])
theorem t199504_ok : checkTreeNode 11 72 13 [3,1,0,10,6,2,9,0,5,7] [] [] t199504 = true := by
  dsimp only [t199504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216017_ok,t216018_ok,t216019_ok]
  decide +kernel
def t199503 : CertTree := (.branch false t216014 [(2,t216015),(7,t216016)])
theorem t199503_ok : checkTreeNode 11 72 13 [3,1,0,6,9,2,8,0,5,7] [] [] t199503 = true := by
  dsimp only [t199503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216014_ok,t216015_ok,t216016_ok]
  decide +kernel
def t172275 : CertTree := (.advance 7 9 t199528)
theorem t172275_ok : checkTreeNode 11 72 12 [3,1,0,9,8,2,0,7,5,6] [] [] t172275 = true := by
  dsimp only [t172275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199528_ok]
  decide +kernel
def t172274 : CertTree := (.branch false t199524 [(2,t199525),(3,t199526),(7,t199527)])
theorem t172274_ok : checkTreeNode 11 72 12 [3,1,0,0,8,2,7,0,5,6] [] [] t172274 = true := by
  dsimp only [t172274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199524_ok,t199525_ok,t199526_ok,t199527_ok]
  decide +kernel
def t172273 : CertTree := (.branch false t199521 [(2,t199522),(4,t199523)])
theorem t172273_ok : checkTreeNode 11 72 12 [3,1,0,8,0,2,7,10,5,6] [] [] t172273 = true := by
  dsimp only [t172273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199521_ok,t199522_ok,t199523_ok]
  decide +kernel
def t172272 : CertTree := (.advance 4 6 t199520)
theorem t172272_ok : checkTreeNode 11 72 12 [3,1,0,8,10,2,7,0,5,6] [] [] t172272 = true := by
  dsimp only [t172272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199520_ok]
  decide +kernel
def t172271 : CertTree := (.branch false t199516 [(2,t199517),(3,t199518),(7,t199519)])
theorem t172271_ok : checkTreeNode 11 72 12 [3,1,0,0,7,2,8,0,5,6] [] [] t172271 = true := by
  dsimp only [t172271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199516_ok,t199517_ok,t199518_ok,t199519_ok]
  decide +kernel
def t172270 : CertTree := (.advance 5 7 t199515)
theorem t172270_ok : checkTreeNode 11 72 12 [3,1,0,8,7,2,10,0,5,6] [] [] t172270 = true := by
  dsimp only [t172270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199515_ok]
  decide +kernel
def t172269 : CertTree := (.branch false t199512 [(2,t199513),(4,t199514)])
theorem t172269_ok : checkTreeNode 11 72 12 [3,1,0,7,0,2,8,9,5,6] [] [] t172269 = true := by
  dsimp only [t172269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199512_ok,t199513_ok,t199514_ok]
  decide +kernel
def t172268 : CertTree := (.branch false t199509 [(2,t199510),(6,t199511)])
theorem t172268_ok : checkTreeNode 11 72 12 [3,1,0,7,8,2,0,9,5,6] [] [] t172268 = true := by
  dsimp only [t172268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199509_ok,t199510_ok,t199511_ok]
  decide +kernel
def t172267 : CertTree := (.advance 8 10 t199508)
theorem t172267_ok : checkTreeNode 11 72 12 [3,1,0,9,8,2,0,6,5,7] [] [] t172267 = true := by
  dsimp only [t172267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199508_ok]
  decide +kernel
def t172266 : CertTree := (.advance 8 10 t199507)
theorem t172266_ok : checkTreeNode 11 72 12 [3,1,0,10,9,2,6,0,5,7] [] [] t172266 = true := by
  dsimp only [t172266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199507_ok]
  decide +kernel
def t172265 : CertTree := (.advance 8 10 t199506)
theorem t172265_ok : checkTreeNode 11 72 12 [3,1,10,9,0,2,6,0,5,7] [] [] t172265 = true := by
  dsimp only [t172265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199506_ok]
  decide +kernel
def t172264 : CertTree := (.advance 8 10 t199505)
theorem t172264_ok : checkTreeNode 11 72 12 [3,1,0,10,6,2,11,9,5,7] [] [] t172264 = true := by
  dsimp only [t172264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199505_ok]
  decide +kernel
def t172263 : CertTree := (.conflictDup 1 3 8 10)
theorem t172263_ok : checkTreeNode 11 72 12 [3,1,11,10,6,2,0,9,5,7] [] [] t172263 = true := by
  decide +kernel
def t172262 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t172262_ok : checkTreeNode 11 72 12 [3,1,0,10,6,2,0,9,5,7] [11] [] t172262 = true := by
  decide +kernel
def t172261 : CertTree := (.advance 8 10 t199504)
theorem t172261_ok : checkTreeNode 11 72 12 [3,1,0,10,6,2,9,0,5,7] [] [] t172261 = true := by
  dsimp only [t172261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199504_ok]
  decide +kernel
def t172260 : CertTree := (.advance 8 10 t199503)
theorem t172260_ok : checkTreeNode 11 72 12 [3,1,0,6,9,2,8,0,5,7] [] [] t172260 = true := by
  dsimp only [t172260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199503_ok]
  decide +kernel
def t137091 : CertTree := (.advance 8 10 t172275)
theorem t137091_ok : checkTreeNode 11 72 11 [3,1,0,9,8,2,0,7,5,6] [] [] t137091 = true := by
  dsimp only [t137091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172275_ok]
  decide +kernel
def t137090 : CertTree := (.advance 8 10 t172274)
theorem t137090_ok : checkTreeNode 11 72 11 [3,1,0,0,8,2,7,0,5,6] [] [] t137090 = true := by
  dsimp only [t137090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172274_ok]
  decide +kernel
def t137089 : CertTree := (.advance 8 10 t172273)
theorem t137089_ok : checkTreeNode 11 72 11 [3,1,0,8,0,2,7,10,5,6] [] [] t137089 = true := by
  dsimp only [t137089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172273_ok]
  decide +kernel
def t137088 : CertTree := (.advance 8 10 t172272)
theorem t137088_ok : checkTreeNode 11 72 11 [3,1,0,8,10,2,7,0,5,6] [] [] t137088 = true := by
  dsimp only [t137088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172272_ok]
  decide +kernel
def t137087 : CertTree := (.conflictDup 1 3 8 10)
theorem t137087_ok : checkTreeNode 11 72 11 [3,1,10,8,0,2,7,0,5,6] [] [] t137087 = true := by
  decide +kernel
def t137086 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137086_ok : checkTreeNode 11 72 11 [3,1,0,8,0,2,7,0,5,6] [10] [] t137086 = true := by
  decide +kernel
def t137085 : CertTree := (.conflictDup 4 7 7 10)
theorem t137085_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,10,8,5,6] [] [] t137085 = true := by
  decide +kernel
def t137084 : CertTree := (.conflictDup 3 6 7 10)
theorem t137084_ok : checkTreeNode 11 72 11 [3,1,0,10,7,2,0,8,5,6] [] [] t137084 = true := by
  decide +kernel
def t137083 : CertTree := (.conflictDup 1 3 8 10)
theorem t137083_ok : checkTreeNode 11 72 11 [3,1,10,0,7,2,0,8,5,6] [] [] t137083 = true := by
  decide +kernel
def t137082 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137082_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,0,8,5,6] [10] [] t137082 = true := by
  decide +kernel
def t137081 : CertTree := (.advance 8 10 t172271)
theorem t137081_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,8,0,5,6] [] [] t137081 = true := by
  dsimp only [t137081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172271_ok]
  decide +kernel
def t137080 : CertTree := (.conflictDup 3 5 7 9)
theorem t137080_ok : checkTreeNode 11 72 11 [3,1,0,8,7,2,0,10,5,6] [] [] t137080 = true := by
  decide +kernel
def t137079 : CertTree := (.advance 8 10 t172270)
theorem t137079_ok : checkTreeNode 11 72 11 [3,1,0,8,7,2,10,0,5,6] [] [] t137079 = true := by
  dsimp only [t137079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172270_ok]
  decide +kernel
def t137078 : CertTree := (.conflictDup 1 3 8 10)
theorem t137078_ok : checkTreeNode 11 72 11 [3,1,10,8,7,2,0,0,5,6] [] [] t137078 = true := by
  decide +kernel
def t137077 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137077_ok : checkTreeNode 11 72 11 [3,1,0,8,7,2,0,0,5,6] [10] [] t137077 = true := by
  decide +kernel
def t137076 : CertTree := (.advance 8 10 t172269)
theorem t137076_ok : checkTreeNode 11 72 11 [3,1,0,7,0,2,8,9,5,6] [] [] t137076 = true := by
  dsimp only [t137076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172269_ok]
  decide +kernel
def t137075 : CertTree := (.advance 8 10 t172268)
theorem t137075_ok : checkTreeNode 11 72 11 [3,1,0,7,8,2,0,9,5,6] [] [] t137075 = true := by
  dsimp only [t137075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172268_ok]
  decide +kernel
def t137074 : CertTree := (.advance 7 9 t172267)
theorem t137074_ok : checkTreeNode 11 72 11 [3,1,0,9,8,2,0,6,5,7] [] [] t137074 = true := by
  dsimp only [t137074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172267_ok]
  decide +kernel
def t137073 : CertTree := (.conflictDup 4 7 7 10)
theorem t137073_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,10,6,5,8] [] [] t137073 = true := by
  decide +kernel
def t137072 : CertTree := (.conflictDup 3 6 7 10)
theorem t137072_ok : checkTreeNode 11 72 11 [3,1,0,10,7,2,0,6,5,8] [] [] t137072 = true := by
  decide +kernel
def t137071 : CertTree := (.conflictDup 1 3 7 9)
theorem t137071_ok : checkTreeNode 11 72 11 [3,1,10,0,7,2,0,6,5,8] [] [] t137071 = true := by
  decide +kernel
def t137070 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137070_ok : checkTreeNode 11 72 11 [3,1,0,0,7,2,0,6,5,8] [10] [] t137070 = true := by
  decide +kernel
def t137069 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t137069_ok : checkTreeNode 11 72 11 [3,1,0,0,9,2,6,10,5,7] [] [] t137069 = true := by
  decide +kernel
def t137068 : CertTree := (.advance 4 6 t172266)
theorem t137068_ok : checkTreeNode 11 72 11 [3,1,0,10,9,2,6,0,5,7] [] [] t137068 = true := by
  dsimp only [t137068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172266_ok]
  decide +kernel
def t137067 : CertTree := (.conflictDup 1 3 4 6)
theorem t137067_ok : checkTreeNode 11 72 11 [3,1,10,0,9,2,6,0,5,7] [] [] t137067 = true := by
  decide +kernel
def t137066 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t137066_ok : checkTreeNode 11 72 11 [3,1,0,0,9,2,6,0,5,7] [10] [] t137066 = true := by
  decide +kernel
def t137065 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t137065_ok : checkTreeNode 11 72 11 [3,1,0,9,0,2,6,10,5,7] [] [] t137065 = true := by
  decide +kernel
def t137064 : CertTree := (.conflictDup 4 6 8 10)
theorem t137064_ok : checkTreeNode 11 72 11 [3,1,0,9,10,2,6,0,5,7] [] [] t137064 = true := by
  decide +kernel
def t137063 : CertTree := (.advance 1 3 t172265)
theorem t137063_ok : checkTreeNode 11 72 11 [3,1,10,9,0,2,6,0,5,7] [] [] t137063 = true := by
  dsimp only [t137063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172265_ok]
  decide +kernel
def t137062 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137062_ok : checkTreeNode 11 72 11 [3,1,0,9,0,2,6,0,5,7] [10] [] t137062 = true := by
  decide +kernel
def t137061 : CertTree := (.conflictDup 5 7 8 10)
theorem t137061_ok : checkTreeNode 11 72 11 [3,1,0,0,6,2,10,9,5,7] [] [] t137061 = true := by
  decide +kernel
def t137060 : CertTree := (.branch false t172262 [(2,t172263),(6,t172264)])
theorem t137060_ok : checkTreeNode 11 72 11 [3,1,0,10,6,2,0,9,5,7] [] [] t137060 = true := by
  dsimp only [t137060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172262_ok,t172263_ok,t172264_ok]
  decide +kernel
def t137059 : CertTree := (.conflictDup 0 3 7 9)
theorem t137059_ok : checkTreeNode 11 72 11 [3,1,10,0,6,2,0,9,5,7] [] [] t137059 = true := by
  decide +kernel
def t137058 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137058_ok : checkTreeNode 11 72 11 [3,1,0,0,6,2,0,9,5,7] [10] [] t137058 = true := by
  decide +kernel
def t137057 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t137057_ok : checkTreeNode 11 72 11 [3,1,0,0,6,2,9,10,5,7] [] [] t137057 = true := by
  decide +kernel
def t137056 : CertTree := (.advance 5 7 t172261)
theorem t137056_ok : checkTreeNode 11 72 11 [3,1,0,10,6,2,9,0,5,7] [] [] t137056 = true := by
  dsimp only [t137056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172261_ok]
  decide +kernel
def t137055 : CertTree := (.conflictDup 1 3 5 7)
theorem t137055_ok : checkTreeNode 11 72 11 [3,1,10,0,6,2,9,0,5,7] [] [] t137055 = true := by
  decide +kernel
def t137054 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t137054_ok : checkTreeNode 11 72 11 [3,1,0,0,6,2,9,0,5,7] [10] [] t137054 = true := by
  decide +kernel
def t137053 : CertTree := (.conflictDup 3 5 7 9)
theorem t137053_ok : checkTreeNode 11 72 11 [3,1,0,9,6,2,0,10,5,7] [] [] t137053 = true := by
  decide +kernel
def t137052 : CertTree := (.conflictDup 5 7 8 10)
theorem t137052_ok : checkTreeNode 11 72 11 [3,1,0,9,6,2,10,0,5,7] [] [] t137052 = true := by
  decide +kernel
def t137051 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t137051_ok : checkTreeNode 11 72 11 [3,1,10,9,6,2,0,0,5,7] [] [] t137051 = true := by
  decide +kernel
def t137050 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137050_ok : checkTreeNode 11 72 11 [3,1,0,9,6,2,0,0,5,7] [10] [] t137050 = true := by
  decide +kernel
def t137049 : CertTree := (.conflictDup 5 7 8 10)
theorem t137049_ok : checkTreeNode 11 72 11 [3,1,0,6,9,2,10,8,5,7] [] [] t137049 = true := by
  decide +kernel
def t137048 : CertTree := (.conflictDup 0 4 7 10)
theorem t137048_ok : checkTreeNode 11 72 11 [3,1,10,6,9,2,0,8,5,7] [] [] t137048 = true := by
  decide +kernel
def t137047 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137047_ok : checkTreeNode 11 72 11 [3,1,0,6,9,2,0,8,5,7] [10] [] t137047 = true := by
  decide +kernel
def t137046 : CertTree := (.advance 4 6 t172260)
theorem t137046_ok : checkTreeNode 11 72 11 [3,1,0,6,9,2,8,0,5,7] [] [] t137046 = true := by
  dsimp only [t137046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172260_ok]
  decide +kernel
def t137045 : CertTree := (.conflictDup 5 7 7 9)
theorem t137045_ok : checkTreeNode 11 72 11 [3,1,0,6,9,2,10,7,5,8] [] [] t137045 = true := by
  decide +kernel
def t137044 : CertTree := (.conflictDup 0 4 7 10)
theorem t137044_ok : checkTreeNode 11 72 11 [3,1,10,6,9,2,0,7,5,8] [] [] t137044 = true := by
  decide +kernel
def t137043 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137043_ok : checkTreeNode 11 72 11 [3,1,0,6,9,2,0,7,5,8] [10] [] t137043 = true := by
  decide +kernel
def t98197 : CertTree := (.conflictDup 5 7 8 10)
theorem t98197_ok : checkTreeNode 11 72 10 [3,1,0,0,8,2,9,7,5,6] [] [] t98197 = true := by
  decide +kernel
def t98196 : CertTree := (.advance 4 6 t137091)
theorem t98196_ok : checkTreeNode 11 72 10 [3,1,0,9,8,2,0,7,5,6] [] [] t98196 = true := by
  dsimp only [t98196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137091_ok]
  decide +kernel
def t98195 : CertTree := (.conflictDup 1 3 4 6)
theorem t98195_ok : checkTreeNode 11 72 10 [3,1,9,0,8,2,0,7,5,6] [] [] t98195 = true := by
  decide +kernel
def t98194 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t98194_ok : checkTreeNode 11 72 10 [3,1,0,0,8,2,0,7,5,6] [9] [] t98194 = true := by
  decide +kernel
def t98193 : CertTree := (.conflictDup 5 7 8 10)
theorem t98193_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,9,7,5,6] [] [] t98193 = true := by
  decide +kernel
def t98192 : CertTree := (.conflictDup 4 6 8 10)
theorem t98192_ok : checkTreeNode 11 72 10 [3,1,0,8,9,2,0,7,5,6] [] [] t98192 = true := by
  decide +kernel
def t98191 : CertTree := (.conflictDup 1 4 7 10)
theorem t98191_ok : checkTreeNode 11 72 10 [3,1,9,8,0,2,0,7,5,6] [] [] t98191 = true := by
  decide +kernel
def t98190 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98190_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,0,7,5,6] [9] [] t98190 = true := by
  decide +kernel
def t98189 : CertTree := (.advance 4 6 t137090)
theorem t98189_ok : checkTreeNode 11 72 10 [3,1,0,0,8,2,7,0,5,6] [] [] t98189 = true := by
  dsimp only [t98189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137090_ok]
  decide +kernel
def t98188 : CertTree := (.branch false t137086 [(2,t137087),(4,t137088),(7,t137089)])
theorem t98188_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,7,0,5,6] [] [] t98188 = true := by
  dsimp only [t98188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137086_ok,t137087_ok,t137088_ok,t137089_ok]
  decide +kernel
def t98187 : CertTree := (.branch false t137082 [(2,t137083),(3,t137084),(6,t137085)])
theorem t98187_ok : checkTreeNode 11 72 10 [3,1,0,0,7,2,0,8,5,6] [] [] t98187 = true := by
  dsimp only [t98187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137082_ok,t137083_ok,t137084_ok,t137085_ok]
  decide +kernel
def t98186 : CertTree := (.advance 5 7 t137081)
theorem t98186_ok : checkTreeNode 11 72 10 [3,1,0,0,7,2,8,0,5,6] [] [] t98186 = true := by
  dsimp only [t98186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137081_ok]
  decide +kernel
def t98185 : CertTree := (.branch false t137077 [(2,t137078),(6,t137079),(7,t137080)])
theorem t98185_ok : checkTreeNode 11 72 10 [3,1,0,8,7,2,0,0,5,6] [] [] t98185 = true := by
  dsimp only [t98185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137077_ok,t137078_ok,t137079_ok,t137080_ok]
  decide +kernel
def t98184 : CertTree := (.conflictDup 5 7 8 10)
theorem t98184_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,9,8,5,6] [] [] t98184 = true := by
  decide +kernel
def t98183 : CertTree := (.conflictDup 4 6 8 10)
theorem t98183_ok : checkTreeNode 11 72 10 [3,1,0,7,9,2,0,8,5,6] [] [] t98183 = true := by
  decide +kernel
def t98182 : CertTree := (.conflictDup 0 3 7 9)
theorem t98182_ok : checkTreeNode 11 72 10 [3,1,9,7,0,2,0,8,5,6] [] [] t98182 = true := by
  decide +kernel
def t98181 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98181_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,0,8,5,6] [9] [] t98181 = true := by
  decide +kernel
def t98180 : CertTree := (.advance 5 7 t137076)
theorem t98180_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,8,9,5,6] [] [] t98180 = true := by
  dsimp only [t98180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137076_ok]
  decide +kernel
def t98179 : CertTree := (.conflictDup 4 6 8 10)
theorem t98179_ok : checkTreeNode 11 72 10 [3,1,0,7,9,2,8,0,5,6] [] [] t98179 = true := by
  decide +kernel
def t98178 : CertTree := (.conflictDup 1 3 5 7)
theorem t98178_ok : checkTreeNode 11 72 10 [3,1,9,7,0,2,8,0,5,6] [] [] t98178 = true := by
  decide +kernel
def t98177 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t98177_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,8,0,5,6] [9] [] t98177 = true := by
  decide +kernel
def t98176 : CertTree := (.advance 4 6 t137075)
theorem t98176_ok : checkTreeNode 11 72 10 [3,1,0,7,8,2,0,9,5,6] [] [] t98176 = true := by
  dsimp only [t98176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137075_ok]
  decide +kernel
def t98175 : CertTree := (.conflictDup 5 7 8 10)
theorem t98175_ok : checkTreeNode 11 72 10 [3,1,0,7,8,2,9,0,5,6] [] [] t98175 = true := by
  decide +kernel
def t98174 : CertTree := (.conflictDup 1 3 4 6)
theorem t98174_ok : checkTreeNode 11 72 10 [3,1,9,7,8,2,0,0,5,6] [] [] t98174 = true := by
  decide +kernel
def t98173 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t98173_ok : checkTreeNode 11 72 10 [3,1,0,7,8,2,0,0,5,6] [9] [] t98173 = true := by
  decide +kernel
def t98172 : CertTree := (.conflictDup 5 7 7 9)
theorem t98172_ok : checkTreeNode 11 72 10 [3,1,0,0,8,2,9,6,5,7] [] [] t98172 = true := by
  decide +kernel
def t98171 : CertTree := (.advance 4 6 t137074)
theorem t98171_ok : checkTreeNode 11 72 10 [3,1,0,9,8,2,0,6,5,7] [] [] t98171 = true := by
  dsimp only [t98171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137074_ok]
  decide +kernel
def t98170 : CertTree := (.conflictDup 1 3 4 6)
theorem t98170_ok : checkTreeNode 11 72 10 [3,1,9,0,8,2,0,6,5,7] [] [] t98170 = true := by
  decide +kernel
def t98169 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t98169_ok : checkTreeNode 11 72 10 [3,1,0,0,8,2,0,6,5,7] [9] [] t98169 = true := by
  decide +kernel
def t98168 : CertTree := (.conflictDup 5 7 7 9)
theorem t98168_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,9,6,5,7] [] [] t98168 = true := by
  decide +kernel
def t98167 : CertTree := (.conflictDup 4 6 7 9)
theorem t98167_ok : checkTreeNode 11 72 10 [3,1,0,8,9,2,0,6,5,7] [] [] t98167 = true := by
  decide +kernel
def t98166 : CertTree := (.conflictDup 1 4 7 10)
theorem t98166_ok : checkTreeNode 11 72 10 [3,1,9,8,0,2,0,6,5,7] [] [] t98166 = true := by
  decide +kernel
def t98165 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98165_ok : checkTreeNode 11 72 10 [3,1,0,8,0,2,0,6,5,7] [9] [] t98165 = true := by
  decide +kernel
def t98164 : CertTree := (.branch false t137070 [(2,t137071),(3,t137072),(6,t137073)])
theorem t98164_ok : checkTreeNode 11 72 10 [3,1,0,0,7,2,0,6,5,8] [] [] t98164 = true := by
  dsimp only [t98164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137070_ok,t137071_ok,t137072_ok,t137073_ok]
  decide +kernel
def t98163 : CertTree := (.conflictDup 5 7 7 9)
theorem t98163_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,9,6,5,8] [] [] t98163 = true := by
  decide +kernel
def t98162 : CertTree := (.conflictDup 4 6 7 9)
theorem t98162_ok : checkTreeNode 11 72 10 [3,1,0,7,9,2,0,6,5,8] [] [] t98162 = true := by
  decide +kernel
def t98161 : CertTree := (.conflictDup 0 3 8 10)
theorem t98161_ok : checkTreeNode 11 72 10 [3,1,9,7,0,2,0,6,5,8] [] [] t98161 = true := by
  decide +kernel
def t98160 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98160_ok : checkTreeNode 11 72 10 [3,1,0,7,0,2,0,6,5,8] [9] [] t98160 = true := by
  decide +kernel
def t98159 : CertTree := (.dual 7 [(1,p 0x44f24418820c2)] [])
theorem t98159_ok : checkTreeNode 11 72 10 [3,1,0,0,0,2,6,9,5,7] [] [] t98159 = true := by
  decide +kernel
def t98158 : CertTree := (.branch false t137066 [(2,t137067),(3,t137068),(7,t137069)])
theorem t98158_ok : checkTreeNode 11 72 10 [3,1,0,0,9,2,6,0,5,7] [] [] t98158 = true := by
  dsimp only [t98158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137066_ok,t137067_ok,t137068_ok,t137069_ok]
  decide +kernel
def t98157 : CertTree := (.branch false t137062 [(2,t137063),(4,t137064),(7,t137065)])
theorem t98157_ok : checkTreeNode 11 72 10 [3,1,0,9,0,2,6,0,5,7] [] [] t98157 = true := by
  dsimp only [t98157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137062_ok,t137063_ok,t137064_ok,t137065_ok]
  decide +kernel
def t98156 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t98156_ok : checkTreeNode 11 72 10 [3,1,9,0,0,2,6,0,5,7] [] [] t98156 = true := by
  decide +kernel
def t98155 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t98155_ok : checkTreeNode 11 72 10 [3,1,0,0,0,2,6,0,5,7] [9] [] t98155 = true := by
  decide +kernel
def t98154 : CertTree := (.branch false t137058 [(2,t137059),(3,t137060),(6,t137061)])
theorem t98154_ok : checkTreeNode 11 72 10 [3,1,0,0,6,2,0,9,5,7] [] [] t98154 = true := by
  dsimp only [t98154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137058_ok,t137059_ok,t137060_ok,t137061_ok]
  decide +kernel
def t98153 : CertTree := (.branch false t137054 [(2,t137055),(3,t137056),(7,t137057)])
theorem t98153_ok : checkTreeNode 11 72 10 [3,1,0,0,6,2,9,0,5,7] [] [] t98153 = true := by
  dsimp only [t98153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137054_ok,t137055_ok,t137056_ok,t137057_ok]
  decide +kernel
def t98152 : CertTree := (.branch false t137050 [(2,t137051),(6,t137052),(7,t137053)])
theorem t98152_ok : checkTreeNode 11 72 10 [3,1,0,9,6,2,0,0,5,7] [] [] t98152 = true := by
  dsimp only [t98152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137050_ok,t137051_ok,t137052_ok,t137053_ok]
  decide +kernel
def t98151 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t98151_ok : checkTreeNode 11 72 10 [3,1,9,0,6,2,0,0,5,7] [] [] t98151 = true := by
  decide +kernel
def t98150 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t98150_ok : checkTreeNode 11 72 10 [3,1,0,0,6,2,0,0,5,7] [9] [] t98150 = true := by
  decide +kernel
def t98149 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t98149_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,9,8,5,7] [] [] t98149 = true := by
  decide +kernel
def t98148 : CertTree := (.branch false t137047 [(2,t137048),(6,t137049)])
theorem t98148_ok : checkTreeNode 11 72 10 [3,1,0,6,9,2,0,8,5,7] [] [] t98148 = true := by
  dsimp only [t98148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137047_ok,t137048_ok,t137049_ok]
  decide +kernel
def t98147 : CertTree := (.conflictDup 0 3 7 9)
theorem t98147_ok : checkTreeNode 11 72 10 [3,1,9,6,0,2,0,8,5,7] [] [] t98147 = true := by
  decide +kernel
def t98146 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98146_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,0,8,5,7] [9] [] t98146 = true := by
  decide +kernel
def t98145 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t98145_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,8,9,5,7] [] [] t98145 = true := by
  decide +kernel
def t98144 : CertTree := (.advance 5 7 t137046)
theorem t98144_ok : checkTreeNode 11 72 10 [3,1,0,6,9,2,8,0,5,7] [] [] t98144 = true := by
  dsimp only [t98144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137046_ok]
  decide +kernel
def t98143 : CertTree := (.conflictDup 1 3 5 7)
theorem t98143_ok : checkTreeNode 11 72 10 [3,1,9,6,0,2,8,0,5,7] [] [] t98143 = true := by
  decide +kernel
def t98142 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t98142_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,8,0,5,7] [9] [] t98142 = true := by
  decide +kernel
def t98141 : CertTree := (.conflictDup 3 5 7 9)
theorem t98141_ok : checkTreeNode 11 72 10 [3,1,0,6,8,2,0,9,5,7] [] [] t98141 = true := by
  decide +kernel
def t98140 : CertTree := (.dual 12 [(1,p 0x152907148309414420834618830c2)] [])
theorem t98140_ok : checkTreeNode 11 72 10 [3,1,0,6,8,2,9,0,5,7] [] [] t98140 = true := by
  decide +kernel
def t98139 : CertTree := (.conflictDup 1 3 4 6)
theorem t98139_ok : checkTreeNode 11 72 10 [3,1,9,6,8,2,0,0,5,7] [] [] t98139 = true := by
  decide +kernel
def t98138 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t98138_ok : checkTreeNode 11 72 10 [3,1,0,6,8,2,0,0,5,7] [9] [] t98138 = true := by
  decide +kernel
def t98137 : CertTree := (.dual 10000 [(116,p 0x2a41483c718830c2),(465,p 0x22394824418820c2),(931,p 0x1e314824418820c2)] [])
theorem t98137_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,9,7,5,8] [] [] t98137 = true := by
  decide +kernel
def t98136 : CertTree := (.branch false t137043 [(2,t137044),(6,t137045)])
theorem t98136_ok : checkTreeNode 11 72 10 [3,1,0,6,9,2,0,7,5,8] [] [] t98136 = true := by
  dsimp only [t98136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137043_ok,t137044_ok,t137045_ok]
  decide +kernel
def t98135 : CertTree := (.conflictDup 0 3 8 10)
theorem t98135_ok : checkTreeNode 11 72 10 [3,1,9,6,0,2,0,7,5,8] [] [] t98135 = true := by
  decide +kernel
def t98134 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98134_ok : checkTreeNode 11 72 10 [3,1,0,6,0,2,0,7,5,8] [9] [] t98134 = true := by
  decide +kernel
def t60282 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t60282_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,8,7,5,6] [] [] t60282 = true := by
  decide +kernel
def t60281 : CertTree := (.branch false t98194 [(2,t98195),(3,t98196),(6,t98197)])
theorem t60281_ok : checkTreeNode 11 72 9 [3,1,0,0,8,2,0,7,5,6] [] [] t60281 = true := by
  dsimp only [t60281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98194_ok,t98195_ok,t98196_ok,t98197_ok]
  decide +kernel
def t60280 : CertTree := (.branch false t98190 [(2,t98191),(4,t98192),(6,t98193)])
theorem t60280_ok : checkTreeNode 11 72 9 [3,1,0,8,0,2,0,7,5,6] [] [] t60280 = true := by
  dsimp only [t60280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98190_ok,t98191_ok,t98192_ok,t98193_ok]
  decide +kernel
def t60279 : CertTree := (.conflictDup 0 3 7 9)
theorem t60279_ok : checkTreeNode 11 72 9 [3,1,8,0,0,2,0,7,5,6] [] [] t60279 = true := by
  decide +kernel
def t60278 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60278_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,0,7,5,6] [8] [] t60278 = true := by
  decide +kernel
def t60277 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t60277_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,7,8,5,6] [] [] t60277 = true := by
  decide +kernel
def t60276 : CertTree := (.advance 5 7 t98189)
theorem t60276_ok : checkTreeNode 11 72 9 [3,1,0,0,8,2,7,0,5,6] [] [] t60276 = true := by
  dsimp only [t60276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98189_ok]
  decide +kernel
def t60275 : CertTree := (.advance 5 7 t98188)
theorem t60275_ok : checkTreeNode 11 72 9 [3,1,0,8,0,2,7,0,5,6] [] [] t60275 = true := by
  dsimp only [t60275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98188_ok]
  decide +kernel
def t60274 : CertTree := (.conflictDup 1 3 5 7)
theorem t60274_ok : checkTreeNode 11 72 9 [3,1,8,0,0,2,7,0,5,6] [] [] t60274 = true := by
  decide +kernel
def t60273 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t60273_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,7,0,5,6] [8] [] t60273 = true := by
  decide +kernel
def t60272 : CertTree := (.advance 4 6 t98187)
theorem t60272_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,0,8,5,6] [] [] t60272 = true := by
  dsimp only [t60272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98187_ok]
  decide +kernel
def t60271 : CertTree := (.advance 4 6 t98186)
theorem t60271_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,8,0,5,6] [] [] t60271 = true := by
  dsimp only [t60271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98186_ok]
  decide +kernel
def t60270 : CertTree := (.advance 4 6 t98185)
theorem t60270_ok : checkTreeNode 11 72 9 [3,1,0,8,7,2,0,0,5,6] [] [] t60270 = true := by
  dsimp only [t60270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98185_ok]
  decide +kernel
def t60269 : CertTree := (.conflictDup 1 3 4 6)
theorem t60269_ok : checkTreeNode 11 72 9 [3,1,8,0,7,2,0,0,5,6] [] [] t60269 = true := by
  decide +kernel
def t60268 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t60268_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,0,0,5,6] [8] [] t60268 = true := by
  decide +kernel
def t60267 : CertTree := (.branch false t98181 [(2,t98182),(4,t98183),(6,t98184)])
theorem t60267_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,0,8,5,6] [] [] t60267 = true := by
  dsimp only [t60267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98181_ok,t98182_ok,t98183_ok,t98184_ok]
  decide +kernel
def t60266 : CertTree := (.branch false t98177 [(2,t98178),(4,t98179),(7,t98180)])
theorem t60266_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,8,0,5,6] [] [] t60266 = true := by
  dsimp only [t60266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98177_ok,t98178_ok,t98179_ok,t98180_ok]
  decide +kernel
def t60265 : CertTree := (.branch false t98173 [(2,t98174),(6,t98175),(7,t98176)])
theorem t60265_ok : checkTreeNode 11 72 9 [3,1,0,7,8,2,0,0,5,6] [] [] t60265 = true := by
  dsimp only [t60265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98173_ok,t98174_ok,t98175_ok,t98176_ok]
  decide +kernel
def t60264 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(1667,p 0x1e39cc)] [])
theorem t60264_ok : checkTreeNode 11 72 9 [3,1,8,7,0,2,0,0,5,6] [] [] t60264 = true := by
  decide +kernel
def t60263 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60263_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,0,0,5,6] [8] [] t60263 = true := by
  decide +kernel
def t60262 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t60262_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,8,6,5,7] [] [] t60262 = true := by
  decide +kernel
def t60261 : CertTree := (.branch false t98169 [(2,t98170),(3,t98171),(6,t98172)])
theorem t60261_ok : checkTreeNode 11 72 9 [3,1,0,0,8,2,0,6,5,7] [] [] t60261 = true := by
  dsimp only [t60261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98169_ok,t98170_ok,t98171_ok,t98172_ok]
  decide +kernel
def t60260 : CertTree := (.branch false t98165 [(2,t98166),(4,t98167),(6,t98168)])
theorem t60260_ok : checkTreeNode 11 72 9 [3,1,0,8,0,2,0,6,5,7] [] [] t60260 = true := by
  dsimp only [t60260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98165_ok,t98166_ok,t98167_ok,t98168_ok]
  decide +kernel
def t60259 : CertTree := (.conflictDup 0 3 8 10)
theorem t60259_ok : checkTreeNode 11 72 9 [3,1,8,0,0,2,0,6,5,7] [] [] t60259 = true := by
  decide +kernel
def t60258 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60258_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,0,6,5,7] [8] [] t60258 = true := by
  decide +kernel
def t60257 : CertTree := (.advance 4 6 t98164)
theorem t60257_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,0,6,5,8] [] [] t60257 = true := by
  dsimp only [t60257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98164_ok]
  decide +kernel
def t60256 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t60256_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,8,6,5,0] [] [] t60256 = true := by
  decide +kernel
def t60255 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t60255_ok : checkTreeNode 11 72 9 [3,1,0,8,7,2,0,6,5,0] [] [] t60255 = true := by
  decide +kernel
def t60254 : CertTree := (.conflictDup 1 3 4 6)
theorem t60254_ok : checkTreeNode 11 72 9 [3,1,8,0,7,2,0,6,5,0] [] [] t60254 = true := by
  decide +kernel
def t60253 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t60253_ok : checkTreeNode 11 72 9 [3,1,0,0,7,2,0,6,5,0] [8] [] t60253 = true := by
  decide +kernel
def t60252 : CertTree := (.branch false t98160 [(2,t98161),(4,t98162),(6,t98163)])
theorem t60252_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,0,6,5,8] [] [] t60252 = true := by
  dsimp only [t60252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98160_ok,t98161_ok,t98162_ok,t98163_ok]
  decide +kernel
def t60251 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t60251_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,8,6,5,0] [] [] t60251 = true := by
  decide +kernel
def t60250 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t60250_ok : checkTreeNode 11 72 9 [3,1,0,7,8,2,0,6,5,0] [] [] t60250 = true := by
  decide +kernel
def t60249 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t60249_ok : checkTreeNode 11 72 9 [3,1,8,7,0,2,0,6,5,0] [] [] t60249 = true := by
  decide +kernel
def t60248 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t60248_ok : checkTreeNode 11 72 9 [3,1,0,7,0,2,0,6,5,0] [8] [] t60248 = true := by
  decide +kernel
def t60247 : CertTree := (.branch false t98155 [(2,t98156),(3,t98157),(4,t98158),(7,t98159)])
theorem t60247_ok : checkTreeNode 11 72 9 [3,1,0,0,0,2,6,0,5,7] [] [] t60247 = true := by
  dsimp only [t60247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98155_ok,t98156_ok,t98157_ok,t98158_ok,t98159_ok]
  decide +kernel
def t60246 : CertTree := (.branch false t98150 [(2,t98151),(3,t98152),(6,t98153),(7,t98154)])
theorem t60246_ok : checkTreeNode 11 72 9 [3,1,0,0,6,2,0,0,5,7] [] [] t60246 = true := by
  dsimp only [t60246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98150_ok,t98151_ok,t98152_ok,t98153_ok,t98154_ok]
  decide +kernel
def t60245 : CertTree := (.branch false t98146 [(2,t98147),(4,t98148),(6,t98149)])
theorem t60245_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,0,8,5,7] [] [] t60245 = true := by
  dsimp only [t60245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98146_ok,t98147_ok,t98148_ok,t98149_ok]
  decide +kernel
def t60244 : CertTree := (.branch false t98142 [(2,t98143),(4,t98144),(7,t98145)])
theorem t60244_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,8,0,5,7] [] [] t60244 = true := by
  dsimp only [t60244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98142_ok,t98143_ok,t98144_ok,t98145_ok]
  decide +kernel
def t60243 : CertTree := (.branch false t98138 [(2,t98139),(6,t98140),(7,t98141)])
theorem t60243_ok : checkTreeNode 11 72 9 [3,1,0,6,8,2,0,0,5,7] [] [] t60243 = true := by
  dsimp only [t60243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98138_ok,t98139_ok,t98140_ok,t98141_ok]
  decide +kernel
def t60242 : CertTree := (.conflictDup 0 3 8 10)
theorem t60242_ok : checkTreeNode 11 72 9 [3,1,8,6,0,2,0,0,5,7] [] [] t60242 = true := by
  decide +kernel
def t60241 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60241_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,0,0,5,7] [8] [] t60241 = true := by
  decide +kernel
def t60240 : CertTree := (.branch false t98134 [(2,t98135),(4,t98136),(6,t98137)])
theorem t60240_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,0,7,5,8] [] [] t60240 = true := by
  dsimp only [t60240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98134_ok,t98135_ok,t98136_ok,t98137_ok]
  decide +kernel
def t60239 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t60239_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,8,7,5,0] [] [] t60239 = true := by
  decide +kernel
def t60238 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t60238_ok : checkTreeNode 11 72 9 [3,1,0,6,8,2,0,7,5,0] [] [] t60238 = true := by
  decide +kernel
def t60237 : CertTree := (.conflictDup 0 3 7 9)
theorem t60237_ok : checkTreeNode 11 72 9 [3,1,8,6,0,2,0,7,5,0] [] [] t60237 = true := by
  decide +kernel
def t60236 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t60236_ok : checkTreeNode 11 72 9 [3,1,0,6,0,2,0,7,5,0] [8] [] t60236 = true := by
  decide +kernel
def t30717 : CertTree := (.branch false t60278 [(2,t60279),(3,t60280),(4,t60281),(6,t60282)])
theorem t30717_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,0,7,5,6] [] [] t30717 = true := by
  dsimp only [t30717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60278_ok,t60279_ok,t60280_ok,t60281_ok,t60282_ok]
  decide +kernel
def t30716 : CertTree := (.branch false t60273 [(2,t60274),(3,t60275),(4,t60276),(7,t60277)])
theorem t30716_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,7,0,5,6] [] [] t30716 = true := by
  dsimp only [t30716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60273_ok,t60274_ok,t60275_ok,t60276_ok,t60277_ok]
  decide +kernel
def t30715 : CertTree := (.branch false t60268 [(2,t60269),(3,t60270),(6,t60271),(7,t60272)])
theorem t30715_ok : checkTreeNode 11 72 8 [3,1,0,0,7,2,0,0,5,6] [] [] t30715 = true := by
  dsimp only [t30715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60268_ok,t60269_ok,t60270_ok,t60271_ok,t60272_ok]
  decide +kernel
def t30714 : CertTree := (.branch false t60263 [(2,t60264),(4,t60265),(6,t60266),(7,t60267)])
theorem t30714_ok : checkTreeNode 11 72 8 [3,1,0,7,0,2,0,0,5,6] [] [] t30714 = true := by
  dsimp only [t30714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60263_ok,t60264_ok,t60265_ok,t60266_ok,t60267_ok]
  decide +kernel
def t30713 : CertTree := (.conflictDup 0 3 8 10)
theorem t30713_ok : checkTreeNode 11 72 8 [3,1,7,0,0,2,0,0,5,6] [] [] t30713 = true := by
  decide +kernel
def t30712 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t30712_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,0,0,5,6] [7] [] t30712 = true := by
  decide +kernel
def t30711 : CertTree := (.branch false t60258 [(2,t60259),(3,t60260),(4,t60261),(6,t60262)])
theorem t30711_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,0,6,5,7] [] [] t30711 = true := by
  dsimp only [t30711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60258_ok,t60259_ok,t60260_ok,t60261_ok,t60262_ok]
  decide +kernel
def t30710 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t30710_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,7,6,5,0] [] [] t30710 = true := by
  decide +kernel
def t30709 : CertTree := (.branch false t60253 [(2,t60254),(3,t60255),(6,t60256),(9,t60257)])
theorem t30709_ok : checkTreeNode 11 72 8 [3,1,0,0,7,2,0,6,5,0] [] [] t30709 = true := by
  dsimp only [t30709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60253_ok,t60254_ok,t60255_ok,t60256_ok,t60257_ok]
  decide +kernel
def t30708 : CertTree := (.branch false t60248 [(2,t60249),(4,t60250),(6,t60251),(9,t60252)])
theorem t30708_ok : checkTreeNode 11 72 8 [3,1,0,7,0,2,0,6,5,0] [] [] t30708 = true := by
  dsimp only [t30708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60248_ok,t60249_ok,t60250_ok,t60251_ok,t60252_ok]
  decide +kernel
def t30707 : CertTree := (.conflictDup 0 3 7 9)
theorem t30707_ok : checkTreeNode 11 72 8 [3,1,7,0,0,2,0,6,5,0] [] [] t30707 = true := by
  decide +kernel
def t30706 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t30706_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,0,6,5,0] [7] [] t30706 = true := by
  decide +kernel
def t30705 : CertTree := (.advance 5 7 t60247)
theorem t30705_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,6,0,5,7] [] [] t30705 = true := by
  dsimp only [t30705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60247_ok]
  decide +kernel
def t30704 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t30704_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,6,7,5,0] [] [] t30704 = true := by
  decide +kernel
def t30703 : CertTree := (.dual 20 [(1,p 0x1529492a520e29061482913c718830c2),(1,p 0xa94a493210710830b1c318818c2),(1,p 0x54a524990838b1c318818c2)] [])
theorem t30703_ok : checkTreeNode 11 72 8 [3,1,0,0,7,2,6,0,5,0] [] [] t30703 = true := by
  decide +kernel
def t30702 : CertTree := (.dual 10003 [(213,p 0x1529492a520e29062239483c718830c2),(1064,p 0x1529492a4a0e25061e394824418820c2),(106,p 0x15294926420e21061a314824418820c2)] [])
theorem t30702_ok : checkTreeNode 11 72 8 [3,1,0,7,0,2,6,0,5,0] [] [] t30702 = true := by
  decide +kernel
def t30701 : CertTree := (.conflictDup 1 3 5 7)
theorem t30701_ok : checkTreeNode 11 72 8 [3,1,7,0,0,2,6,0,5,0] [] [] t30701 = true := by
  decide +kernel
def t30700 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t30700_ok : checkTreeNode 11 72 8 [3,1,0,0,0,2,6,0,5,0] [7] [] t30700 = true := by
  decide +kernel
def t30699 : CertTree := (.advance 4 6 t60246)
theorem t30699_ok : checkTreeNode 11 72 8 [3,1,0,0,6,2,0,0,5,7] [] [] t30699 = true := by
  dsimp only [t30699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60246_ok]
  decide +kernel
def t30698 : CertTree := (.dual 10002 [(702,p 0x15294914a41528e612728f34618830c2),(175,p 0x15294914a41120e60e728d1c318818c2),(351,p 0x54a52478e73091c318818c2),(5263,p 0x5294)] [])
theorem t30698_ok : checkTreeNode 11 72 8 [3,1,0,0,6,2,0,7,5,0] [] [] t30698 = true := by
  decide +kernel
def t30697 : CertTree := (.dual 20 [(1,p 0x1529492a520e29061482913c718830c2),(1,p 0xa94a493210710830b1c318818c2),(1,p 0x54a524990838b1c318818c2)] [])
theorem t30697_ok : checkTreeNode 11 72 8 [3,1,0,0,6,2,7,0,5,0] [] [] t30697 = true := by
  decide +kernel
def t30696 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30696_ok : checkTreeNode 11 72 8 [3,1,0,7,6,2,0,0,5,0] [] [] t30696 = true := by
  decide +kernel
def t30695 : CertTree := (.conflictDup 1 3 4 6)
theorem t30695_ok : checkTreeNode 11 72 8 [3,1,7,0,6,2,0,0,5,0] [] [] t30695 = true := by
  decide +kernel
def t30694 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t30694_ok : checkTreeNode 11 72 8 [3,1,0,0,6,2,0,0,5,0] [7] [] t30694 = true := by
  decide +kernel
def t30693 : CertTree := (.branch false t60241 [(2,t60242),(4,t60243),(6,t60244),(7,t60245)])
theorem t30693_ok : checkTreeNode 11 72 8 [3,1,0,6,0,2,0,0,5,7] [] [] t30693 = true := by
  dsimp only [t30693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60241_ok,t60242_ok,t60243_ok,t60244_ok,t60245_ok]
  decide +kernel
def t30692 : CertTree := (.branch false t60236 [(2,t60237),(4,t60238),(6,t60239),(9,t60240)])
theorem t30692_ok : checkTreeNode 11 72 8 [3,1,0,6,0,2,0,7,5,0] [] [] t30692 = true := by
  dsimp only [t30692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60236_ok,t60237_ok,t60238_ok,t60239_ok,t60240_ok]
  decide +kernel
def t30691 : CertTree := (.dual 10003 [(213,p 0x1529492a520e29062239483c718830c2),(1064,p 0x1529492a4a0e25061e394824418820c2),(106,p 0x15294926420e21061a314824418820c2)] [])
theorem t30691_ok : checkTreeNode 11 72 8 [3,1,0,6,0,2,7,0,5,0] [] [] t30691 = true := by
  decide +kernel
def t30690 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30690_ok : checkTreeNode 11 72 8 [3,1,0,6,7,2,0,0,5,0] [] [] t30690 = true := by
  decide +kernel
def t30689 : CertTree := (.dual 10000 [(385,p 0x1529492aa92730f1ca40e51852882942),(1153,p 0x54a524aa641cc3462902946),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t30689_ok : checkTreeNode 11 72 8 [3,1,7,6,0,2,0,0,5,0] [] [] t30689 = true := by
  decide +kernel
def t30688 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30688_ok : checkTreeNode 11 72 8 [3,1,0,6,0,2,0,0,5,0] [7] [] t30688 = true := by
  decide +kernel
def t12756 : CertTree := (.branch false t30712 [(2,t30713),(3,t30714),(4,t30715),(6,t30716),(7,t30717)])
theorem t12756_ok : checkTreeNode 11 72 7 [3,1,0,0,0,2,0,0,5,6] [] [] t12756 = true := by
  dsimp only [t12756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30712_ok,t30713_ok,t30714_ok,t30715_ok,t30716_ok,t30717_ok]
  decide +kernel
def t12755 : CertTree := (.branch false t30706 [(2,t30707),(3,t30708),(4,t30709),(6,t30710),(9,t30711)])
theorem t12755_ok : checkTreeNode 11 72 7 [3,1,0,0,0,2,0,6,5,0] [] [] t12755 = true := by
  dsimp only [t12755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30706_ok,t30707_ok,t30708_ok,t30709_ok,t30710_ok,t30711_ok]
  decide +kernel
def t12754 : CertTree := (.branch false t30700 [(2,t30701),(3,t30702),(4,t30703),(7,t30704),(9,t30705)])
theorem t12754_ok : checkTreeNode 11 72 7 [3,1,0,0,0,2,6,0,5,0] [] [] t12754 = true := by
  dsimp only [t12754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30700_ok,t30701_ok,t30702_ok,t30703_ok,t30704_ok,t30705_ok]
  decide +kernel
def t12753 : CertTree := (.branch false t30694 [(2,t30695),(3,t30696),(6,t30697),(7,t30698),(9,t30699)])
theorem t12753_ok : checkTreeNode 11 72 7 [3,1,0,0,6,2,0,0,5,0] [] [] t12753 = true := by
  dsimp only [t12753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30694_ok,t30695_ok,t30696_ok,t30697_ok,t30698_ok,t30699_ok]
  decide +kernel
def t12752 : CertTree := (.branch false t30688 [(2,t30689),(4,t30690),(6,t30691),(7,t30692),(9,t30693)])
theorem t12752_ok : checkTreeNode 11 72 7 [3,1,0,6,0,2,0,0,5,0] [] [] t12752 = true := by
  dsimp only [t12752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30688_ok,t30689_ok,t30690_ok,t30691_ok,t30692_ok,t30693_ok]
  decide +kernel
def t12751 : CertTree := (.dual 4 [(1,p 0xa94a4933c73986962106),(1,p 0x2a52924cf1ce6162108)] [])
theorem t12751_ok : checkTreeNode 11 72 7 [3,1,6,0,0,2,0,0,5,0] [] [] t12751 = true := by
  decide +kernel
def t12750 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f34518828c2),(2,p 0x54a524aaa41cc3cd2c418820c2),(2,p 0x54a524a9e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t12750_ok : checkTreeNode 11 72 7 [3,1,0,0,0,2,0,0,5,0] [6] [] t12750 = true := by
  decide +kernel
def t4115 : CertTree := (.dual 10000 [(769,p 0x55554941c89e58a41852082102),(769,p 0x5554c941c79e58841842082102),(770,p 0x55544841c7962108),(769,p 0x55321081e294a),(769,p 0x5494a4294a),(3077,p 0x5294)] [])
theorem t4115_ok : checkTreeNode 11 72 6 [3,1,5,0,0,0,2,0,0,0] [] [] t4115 = true := by
  decide +kernel
def t4114 : CertTree := (.dual 30 [(1,p 0xaaaa94839544f34518828c2),(2,p 0xaaaa9483913cd2c418820c2),(2,p 0x2aa94840f34b1c318818c2),(1,p 0x54a4a46962108),(9,p 0x5294)] [])
theorem t4114_ok : checkTreeNode 11 72 6 [3,1,0,0,0,0,2,0,0,0] [5] [] t4114 = true := by
  decide +kernel
def t4036 : CertTree := (.branch false t12750 [(2,t12751),(3,t12752),(4,t12753),(6,t12754),(7,t12755),(9,t12756)])
theorem t4036_ok : checkTreeNode 11 72 6 [3,1,0,0,0,2,0,0,5,0] [] [] t4036 = true := by
  dsimp only [t4036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12750_ok,t12751_ok,t12752_ok,t12753_ok,t12754_ok,t12755_ok,t12756_ok]
  decide +kernel
end Pure11L72
