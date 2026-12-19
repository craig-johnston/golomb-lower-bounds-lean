import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228826 : CertTree := (.conflictDup 1 4 6 9)
theorem t228826_ok : checkTreeNode 11 72 17 [1,3,9,14,5,6,16,2,8,7] [] [] t228826 = true := by
  decide +kernel
def t228825 : CertTree := (.dual 1 [] [])
theorem t228825_ok : checkTreeNode 11 72 17 [1,3,9,14,5,6,0,2,8,7] [16] [] t228825 = true := by
  decide +kernel
def t226400 : CertTree := (.branch false t228825 [(6,t228826)])
theorem t226400_ok : checkTreeNode 11 72 16 [1,3,9,14,5,6,0,2,8,7] [] [] t226400 = true := by
  dsimp only [t226400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228825_ok,t228826_ok]
  decide +kernel
def t221575 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t221575_ok : checkTreeNode 11 72 15 [1,3,9,0,5,6,14,2,8,7] [] [] t221575 = true := by
  decide +kernel
def t221574 : CertTree := (.advance 8 10 t226400)
theorem t221574_ok : checkTreeNode 11 72 15 [1,3,9,14,5,6,0,2,8,7] [] [] t221574 = true := by
  dsimp only [t221574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226400_ok]
  decide +kernel
def t221573 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t221573_ok : checkTreeNode 11 72 15 [1,3,9,0,5,6,0,2,8,7] [14] [] t221573 = true := by
  decide +kernel
def t221572 : CertTree := (.conflictDup 1 3 7 10)
theorem t221572_ok : checkTreeNode 11 72 15 [1,3,14,6,5,13,10,2,7,8] [] [] t221572 = true := by
  decide +kernel
def t221571 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221571_ok : checkTreeNode 11 72 15 [1,3,0,6,5,13,10,2,7,8] [14] [] t221571 = true := by
  decide +kernel
def t210527 : CertTree := (.branch false t221573 [(3,t221574),(6,t221575)])
theorem t210527_ok : checkTreeNode 11 72 14 [1,3,9,0,5,6,0,2,8,7] [] [] t210527 = true := by
  dsimp only [t210527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221573_ok,t221574_ok,t221575_ok]
  decide +kernel
def t210526 : CertTree := (.branch false t221571 [(2,t221572)])
theorem t210526_ok : checkTreeNode 11 72 14 [1,3,0,6,5,13,10,2,7,8] [] [] t210526 = true := by
  dsimp only [t210526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221571_ok,t221572_ok]
  decide +kernel
def t210525 : CertTree := (.conflictDup 0 3 7 10)
theorem t210525_ok : checkTreeNode 11 72 14 [1,3,13,6,5,0,10,2,7,8] [] [] t210525 = true := by
  decide +kernel
def t210524 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210524_ok : checkTreeNode 11 72 14 [1,3,0,6,5,0,10,2,7,8] [13] [] t210524 = true := by
  decide +kernel
def t210523 : CertTree := (.conflictDup 3 6 6 10)
theorem t210523_ok : checkTreeNode 11 72 14 [1,3,0,5,7,13,9,2,8,6] [] [] t210523 = true := by
  decide +kernel
def t210522 : CertTree := (.conflictDup 1 3 7 10)
theorem t210522_ok : checkTreeNode 11 72 14 [1,3,13,5,7,0,9,2,8,6] [] [] t210522 = true := by
  decide +kernel
def t210521 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210521_ok : checkTreeNode 11 72 14 [1,3,0,5,7,0,9,2,8,6] [13] [] t210521 = true := by
  decide +kernel
def t210520 : CertTree := (.conflictDup 3 6 6 10)
theorem t210520_ok : checkTreeNode 11 72 14 [1,3,0,5,7,13,8,2,9,6] [] [] t210520 = true := by
  decide +kernel
def t210519 : CertTree := (.conflictDup 0 3 7 10)
theorem t210519_ok : checkTreeNode 11 72 14 [1,3,13,5,7,0,8,2,9,6] [] [] t210519 = true := by
  decide +kernel
def t210518 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210518_ok : checkTreeNode 11 72 14 [1,3,0,5,7,0,8,2,9,6] [13] [] t210518 = true := by
  decide +kernel
def t189005 : CertTree := (.conflictDup 3 5 6 8)
theorem t189005_ok : checkTreeNode 11 72 13 [1,3,0,9,5,6,12,2,8,7] [] [] t189005 = true := by
  decide +kernel
def t189004 : CertTree := (.conflictDup 1 3 8 10)
theorem t189004_ok : checkTreeNode 11 72 13 [1,3,12,9,5,6,0,2,8,7] [] [] t189004 = true := by
  decide +kernel
def t189003 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t189003_ok : checkTreeNode 11 72 13 [1,3,0,9,5,6,0,2,8,7] [12] [] t189003 = true := by
  decide +kernel
def t189002 : CertTree := (.advance 0 3 t210527)
theorem t189002_ok : checkTreeNode 11 72 13 [1,3,9,0,5,6,0,2,8,7] [] [] t189002 = true := by
  dsimp only [t189002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210527_ok]
  decide +kernel
def t189001 : CertTree := (.conflictDup 0 3 6 8)
theorem t189001_ok : checkTreeNode 11 72 13 [1,3,10,0,5,6,12,2,7,8] [] [] t189001 = true := by
  decide +kernel
def t189000 : CertTree := (.conflictDup 3 5 7 10)
theorem t189000_ok : checkTreeNode 11 72 13 [1,3,10,12,5,6,0,2,7,8] [] [] t189000 = true := by
  decide +kernel
def t188999 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t188999_ok : checkTreeNode 11 72 13 [1,3,10,0,5,6,0,2,7,8] [12] [] t188999 = true := by
  decide +kernel
def t188998 : CertTree := (.conflictDup 4 6 6 8)
theorem t188998_ok : checkTreeNode 11 72 13 [1,3,0,6,5,9,12,2,8,7] [] [] t188998 = true := by
  decide +kernel
def t188997 : CertTree := (.conflictDup 1 3 8 10)
theorem t188997_ok : checkTreeNode 11 72 13 [1,3,12,6,5,9,0,2,8,7] [] [] t188997 = true := by
  decide +kernel
def t188996 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t188996_ok : checkTreeNode 11 72 13 [1,3,0,6,5,9,0,2,8,7] [12] [] t188996 = true := by
  decide +kernel
def t188995 : CertTree := (.branch false t210524 [(2,t210525),(5,t210526)])
theorem t188995_ok : checkTreeNode 11 72 13 [1,3,0,6,5,0,10,2,7,8] [] [] t188995 = true := by
  dsimp only [t188995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210524_ok,t210525_ok,t210526_ok]
  decide +kernel
def t188994 : CertTree := (.conflictDup 4 6 6 10)
theorem t188994_ok : checkTreeNode 11 72 13 [1,3,0,5,12,11,8,2,7,6] [] [] t188994 = true := by
  decide +kernel
def t188993 : CertTree := (.conflictDup 1 3 7 10)
theorem t188993_ok : checkTreeNode 11 72 13 [1,3,12,5,0,11,8,2,7,6] [] [] t188993 = true := by
  decide +kernel
def t188992 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188992_ok : checkTreeNode 11 72 13 [1,3,0,5,0,11,8,2,7,6] [12] [] t188992 = true := by
  decide +kernel
def t188991 : CertTree := (.conflictDup 4 6 6 10)
theorem t188991_ok : checkTreeNode 11 72 13 [1,3,0,5,11,12,8,2,7,6] [] [] t188991 = true := by
  decide +kernel
def t188990 : CertTree := (.conflictDup 1 3 7 10)
theorem t188990_ok : checkTreeNode 11 72 13 [1,3,12,5,11,0,8,2,7,6] [] [] t188990 = true := by
  decide +kernel
def t188989 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188989_ok : checkTreeNode 11 72 13 [1,3,0,5,11,0,8,2,7,6] [12] [] t188989 = true := by
  decide +kernel
def t188988 : CertTree := (.conflictDup 4 6 6 10)
theorem t188988_ok : checkTreeNode 11 72 13 [1,3,0,5,12,11,7,2,8,6] [] [] t188988 = true := by
  decide +kernel
def t188987 : CertTree := (.conflictDup 0 3 7 10)
theorem t188987_ok : checkTreeNode 11 72 13 [1,3,12,5,0,11,7,2,8,6] [] [] t188987 = true := by
  decide +kernel
def t188986 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188986_ok : checkTreeNode 11 72 13 [1,3,0,5,0,11,7,2,8,6] [12] [] t188986 = true := by
  decide +kernel
def t188985 : CertTree := (.branch false t210521 [(2,t210522),(5,t210523)])
theorem t188985_ok : checkTreeNode 11 72 13 [1,3,0,5,7,0,9,2,8,6] [] [] t188985 = true := by
  dsimp only [t188985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210521_ok,t210522_ok,t210523_ok]
  decide +kernel
def t188984 : CertTree := (.branch false t210518 [(2,t210519),(5,t210520)])
theorem t188984_ok : checkTreeNode 11 72 13 [1,3,0,5,7,0,8,2,9,6] [] [] t188984 = true := by
  dsimp only [t188984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210518_ok,t210519_ok,t210520_ok]
  decide +kernel
def t158701 : CertTree := (.branch false t189003 [(2,t189004),(6,t189005)])
theorem t158701_ok : checkTreeNode 11 72 12 [1,3,0,9,5,6,0,2,8,7] [] [] t158701 = true := by
  dsimp only [t158701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189003_ok,t189004_ok,t189005_ok]
  decide +kernel
def t158700 : CertTree := (.advance 1 3 t189002)
theorem t158700_ok : checkTreeNode 11 72 12 [1,3,9,0,5,6,0,2,8,7] [] [] t158700 = true := by
  dsimp only [t158700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189002_ok]
  decide +kernel
def t158699 : CertTree := (.branch false t188999 [(3,t189000),(6,t189001)])
theorem t158699_ok : checkTreeNode 11 72 12 [1,3,10,0,5,6,0,2,7,8] [] [] t158699 = true := by
  dsimp only [t158699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188999_ok,t189000_ok,t189001_ok]
  decide +kernel
def t158698 : CertTree := (.branch false t188996 [(2,t188997),(6,t188998)])
theorem t158698_ok : checkTreeNode 11 72 12 [1,3,0,6,5,9,0,2,8,7] [] [] t158698 = true := by
  dsimp only [t158698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188996_ok,t188997_ok,t188998_ok]
  decide +kernel
def t158697 : CertTree := (.advance 6 8 t188995)
theorem t158697_ok : checkTreeNode 11 72 12 [1,3,0,6,5,0,10,2,7,8] [] [] t158697 = true := by
  dsimp only [t158697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188995_ok]
  decide +kernel
def t158696 : CertTree := (.conflictDup 4 6 7 9)
theorem t158696_ok : checkTreeNode 11 72 12 [1,3,6,0,5,8,0,2,11,7] [] [] t158696 = true := by
  decide +kernel
def t158695 : CertTree := (.conflictDup 4 6 6 8)
theorem t158695_ok : checkTreeNode 11 72 12 [1,3,6,0,5,8,11,2,0,7] [] [] t158695 = true := by
  decide +kernel
def t158694 : CertTree := (.dual 5 [(1,p 0x1529282641cc)] [])
theorem t158694_ok : checkTreeNode 11 72 12 [1,3,6,11,5,8,0,2,0,7] [] [] t158694 = true := by
  decide +kernel
def t158693 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t158693_ok : checkTreeNode 11 72 12 [1,3,6,0,5,8,0,2,0,7] [11] [] t158693 = true := by
  decide +kernel
def t158692 : CertTree := (.branch false t188992 [(2,t188993),(4,t188994)])
theorem t158692_ok : checkTreeNode 11 72 12 [1,3,0,5,0,11,8,2,7,6] [] [] t158692 = true := by
  dsimp only [t158692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188992_ok,t188993_ok,t188994_ok]
  decide +kernel
def t158691 : CertTree := (.branch false t188989 [(2,t188990),(5,t188991)])
theorem t158691_ok : checkTreeNode 11 72 12 [1,3,0,5,11,0,8,2,7,6] [] [] t158691 = true := by
  dsimp only [t158691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188989_ok,t188990_ok,t188991_ok]
  decide +kernel
def t158690 : CertTree := (.conflictDup 0 3 7 10)
theorem t158690_ok : checkTreeNode 11 72 12 [1,3,11,5,0,0,8,2,7,6] [] [] t158690 = true := by
  decide +kernel
def t158689 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t158689_ok : checkTreeNode 11 72 12 [1,3,0,5,0,0,8,2,7,6] [11] [] t158689 = true := by
  decide +kernel
def t158688 : CertTree := (.conflictDup 4 6 6 9)
theorem t158688_ok : checkTreeNode 11 72 12 [1,3,0,5,11,8,10,2,7,6] [] [] t158688 = true := by
  decide +kernel
def t158687 : CertTree := (.conflictDup 0 3 7 10)
theorem t158687_ok : checkTreeNode 11 72 12 [1,3,11,5,0,8,10,2,7,6] [] [] t158687 = true := by
  decide +kernel
def t158686 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158686_ok : checkTreeNode 11 72 12 [1,3,0,5,0,8,10,2,7,6] [11] [] t158686 = true := by
  decide +kernel
def t158685 : CertTree := (.branch false t188986 [(2,t188987),(4,t188988)])
theorem t158685_ok : checkTreeNode 11 72 12 [1,3,0,5,0,11,7,2,8,6] [] [] t158685 = true := by
  dsimp only [t158685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188986_ok,t188987_ok,t188988_ok]
  decide +kernel
def t158684 : CertTree := (.conflictDup 3 5 7 10)
theorem t158684_ok : checkTreeNode 11 72 12 [1,3,0,5,11,0,7,2,8,6] [] [] t158684 = true := by
  decide +kernel
def t158683 : CertTree := (.conflictDup 1 3 8 10)
theorem t158683_ok : checkTreeNode 11 72 12 [1,3,11,5,0,0,7,2,8,6] [] [] t158683 = true := by
  decide +kernel
def t158682 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t158682_ok : checkTreeNode 11 72 12 [1,3,0,5,0,0,7,2,8,6] [11] [] t158682 = true := by
  decide +kernel
def t158681 : CertTree := (.conflictDup 3 5 8 10)
theorem t158681_ok : checkTreeNode 11 72 12 [1,3,0,5,11,8,7,2,10,6] [] [] t158681 = true := by
  decide +kernel
def t158680 : CertTree := (.conflictDup 2 4 8 10)
theorem t158680_ok : checkTreeNode 11 72 12 [1,3,11,5,0,8,7,2,10,6] [] [] t158680 = true := by
  decide +kernel
def t158679 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158679_ok : checkTreeNode 11 72 12 [1,3,0,5,0,8,7,2,10,6] [11] [] t158679 = true := by
  decide +kernel
def t158678 : CertTree := (.conflictDup 5 7 7 10)
theorem t158678_ok : checkTreeNode 11 72 12 [1,3,0,5,8,11,7,2,10,6] [] [] t158678 = true := by
  decide +kernel
def t158677 : CertTree := (.conflictDup 2 4 8 10)
theorem t158677_ok : checkTreeNode 11 72 12 [1,3,11,5,8,0,7,2,10,6] [] [] t158677 = true := by
  decide +kernel
def t158676 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158676_ok : checkTreeNode 11 72 12 [1,3,0,5,8,0,7,2,10,6] [11] [] t158676 = true := by
  decide +kernel
def t158675 : CertTree := (.conflictDup 5 7 8 10)
theorem t158675_ok : checkTreeNode 11 72 12 [1,3,0,5,8,10,7,2,11,6] [] [] t158675 = true := by
  decide +kernel
def t158674 : CertTree := (.conflictDup 1 4 5 8)
theorem t158674_ok : checkTreeNode 11 72 12 [1,3,11,5,8,10,7,2,0,6] [] [] t158674 = true := by
  decide +kernel
def t158673 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158673_ok : checkTreeNode 11 72 12 [1,3,0,5,8,10,7,2,0,6] [11] [] t158673 = true := by
  decide +kernel
def t158672 : CertTree := (.advance 3 5 t188985)
theorem t158672_ok : checkTreeNode 11 72 12 [1,3,0,5,7,0,9,2,8,6] [] [] t158672 = true := by
  dsimp only [t158672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188985_ok]
  decide +kernel
def t158671 : CertTree := (.advance 3 5 t188984)
theorem t158671_ok : checkTreeNode 11 72 12 [1,3,0,5,7,0,8,2,9,6] [] [] t158671 = true := by
  dsimp only [t158671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188984_ok]
  decide +kernel
def t158670 : CertTree := (.conflictDup 5 7 8 10)
theorem t158670_ok : checkTreeNode 11 72 12 [1,3,0,5,7,9,8,2,11,6] [] [] t158670 = true := by
  decide +kernel
def t158669 : CertTree := (.conflictDup 1 4 5 8)
theorem t158669_ok : checkTreeNode 11 72 12 [1,3,11,5,7,9,8,2,0,6] [] [] t158669 = true := by
  decide +kernel
def t158668 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158668_ok : checkTreeNode 11 72 12 [1,3,0,5,7,9,8,2,0,6] [11] [] t158668 = true := by
  decide +kernel
def t158667 : CertTree := (.conflictDup 3 6 6 10)
theorem t158667_ok : checkTreeNode 11 72 12 [1,3,0,5,11,9,10,2,6,7] [] [] t158667 = true := by
  decide +kernel
def t158666 : CertTree := (.conflictDup 0 3 7 10)
theorem t158666_ok : checkTreeNode 11 72 12 [1,3,11,5,0,9,10,2,6,7] [] [] t158666 = true := by
  decide +kernel
def t158665 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158665_ok : checkTreeNode 11 72 12 [1,3,0,5,0,9,10,2,6,7] [11] [] t158665 = true := by
  decide +kernel
def t158664 : CertTree := (.conflictDup 3 6 6 10)
theorem t158664_ok : checkTreeNode 11 72 12 [1,3,0,5,9,11,10,2,6,7] [] [] t158664 = true := by
  decide +kernel
def t158663 : CertTree := (.conflictDup 0 3 7 10)
theorem t158663_ok : checkTreeNode 11 72 12 [1,3,11,5,9,0,10,2,6,7] [] [] t158663 = true := by
  decide +kernel
def t158662 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158662_ok : checkTreeNode 11 72 12 [1,3,0,5,9,0,10,2,6,7] [11] [] t158662 = true := by
  decide +kernel
def t158661 : CertTree := (.conflictDup 6 8 8 10)
theorem t158661_ok : checkTreeNode 11 72 12 [1,3,0,5,9,10,11,2,6,7] [] [] t158661 = true := by
  decide +kernel
def t158660 : CertTree := (.conflictDup 0 3 7 10)
theorem t158660_ok : checkTreeNode 11 72 12 [1,3,11,5,9,10,0,2,6,7] [] [] t158660 = true := by
  decide +kernel
def t158659 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t158659_ok : checkTreeNode 11 72 12 [1,3,0,5,9,10,0,2,6,7] [11] [] t158659 = true := by
  decide +kernel
def t121820 : CertTree := (.advance 4 6 t158701)
theorem t121820_ok : checkTreeNode 11 72 11 [1,3,0,9,5,6,0,2,8,7] [] [] t121820 = true := by
  dsimp only [t121820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158701_ok]
  decide +kernel
def t121819 : CertTree := (.advance 4 6 t158700)
theorem t121819_ok : checkTreeNode 11 72 11 [1,3,9,0,5,6,0,2,8,7] [] [] t121819 = true := by
  dsimp only [t121819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158700_ok]
  decide +kernel
def t121818 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t121818_ok : checkTreeNode 11 72 11 [1,3,0,0,5,6,10,2,7,8] [] [] t121818 = true := by
  decide +kernel
def t121817 : CertTree := (.conflictDup 3 5 8 10)
theorem t121817_ok : checkTreeNode 11 72 11 [1,3,0,10,5,6,0,2,7,8] [] [] t121817 = true := by
  decide +kernel
def t121816 : CertTree := (.advance 4 6 t158699)
theorem t121816_ok : checkTreeNode 11 72 11 [1,3,10,0,5,6,0,2,7,8] [] [] t121816 = true := by
  dsimp only [t121816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158699_ok]
  decide +kernel
def t121815 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t121815_ok : checkTreeNode 11 72 11 [1,3,0,0,5,6,0,2,7,8] [10] [] t121815 = true := by
  decide +kernel
def t121814 : CertTree := (.advance 3 5 t158698)
theorem t121814_ok : checkTreeNode 11 72 11 [1,3,0,6,5,9,0,2,8,7] [] [] t121814 = true := by
  dsimp only [t121814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158698_ok]
  decide +kernel
def t121813 : CertTree := (.advance 3 5 t158697)
theorem t121813_ok : checkTreeNode 11 72 11 [1,3,0,6,5,0,10,2,7,8] [] [] t121813 = true := by
  dsimp only [t121813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158697_ok]
  decide +kernel
def t121812 : CertTree := (.conflictDup 4 6 8 10)
theorem t121812_ok : checkTreeNode 11 72 11 [1,3,0,6,5,10,0,2,7,8] [] [] t121812 = true := by
  decide +kernel
def t121811 : CertTree := (.dual 10000 [(3333,p 0x79a318a),(3334,p 0x1e318c),(3333,p 0x39ce)] [])
theorem t121811_ok : checkTreeNode 11 72 11 [1,3,10,6,5,0,0,2,7,8] [] [] t121811 = true := by
  decide +kernel
def t121810 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t121810_ok : checkTreeNode 11 72 11 [1,3,0,6,5,0,0,2,7,8] [10] [] t121810 = true := by
  decide +kernel
def t121809 : CertTree := (.branch false t158693 [(3,t158694),(6,t158695),(8,t158696)])
theorem t121809_ok : checkTreeNode 11 72 11 [1,3,6,0,5,8,0,2,0,7] [] [] t121809 = true := by
  dsimp only [t121809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158693_ok,t158694_ok,t158695_ok,t158696_ok]
  decide +kernel
def t121808 : CertTree := (.branch false t158689 [(2,t158690),(4,t158691),(5,t158692)])
theorem t121808_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,8,2,7,6] [] [] t121808 = true := by
  dsimp only [t121808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158689_ok,t158690_ok,t158691_ok,t158692_ok]
  decide +kernel
def t121807 : CertTree := (.branch false t158686 [(2,t158687),(4,t158688)])
theorem t121807_ok : checkTreeNode 11 72 11 [1,3,0,5,0,8,10,2,7,6] [] [] t121807 = true := by
  dsimp only [t121807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158686_ok,t158687_ok,t158688_ok]
  decide +kernel
def t121806 : CertTree := (.conflictDup 3 5 7 10)
theorem t121806_ok : checkTreeNode 11 72 11 [1,3,0,5,10,8,0,2,7,6] [] [] t121806 = true := by
  decide +kernel
def t121805 : CertTree := (.conflictDup 1 3 8 10)
theorem t121805_ok : checkTreeNode 11 72 11 [1,3,10,5,0,8,0,2,7,6] [] [] t121805 = true := by
  decide +kernel
def t121804 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121804_ok : checkTreeNode 11 72 11 [1,3,0,5,0,8,0,2,7,6] [10] [] t121804 = true := by
  decide +kernel
def t121803 : CertTree := (.branch false t158682 [(2,t158683),(4,t158684),(5,t158685)])
theorem t121803_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,7,2,8,6] [] [] t121803 = true := by
  dsimp only [t121803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158682_ok,t158683_ok,t158684_ok,t158685_ok]
  decide +kernel
def t121802 : CertTree := (.branch false t158679 [(2,t158680),(4,t158681)])
theorem t121802_ok : checkTreeNode 11 72 11 [1,3,0,5,0,8,7,2,10,6] [] [] t121802 = true := by
  dsimp only [t121802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158679_ok,t158680_ok,t158681_ok]
  decide +kernel
def t121801 : CertTree := (.conflictDup 3 5 5 7)
theorem t121801_ok : checkTreeNode 11 72 11 [1,3,0,5,10,8,7,2,0,6] [] [] t121801 = true := by
  decide +kernel
def t121800 : CertTree := (.conflictDup 2 4 5 7)
theorem t121800_ok : checkTreeNode 11 72 11 [1,3,10,5,0,8,7,2,0,6] [] [] t121800 = true := by
  decide +kernel
def t121799 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t121799_ok : checkTreeNode 11 72 11 [1,3,0,5,0,8,7,2,0,6] [10] [] t121799 = true := by
  decide +kernel
def t121798 : CertTree := (.branch false t158676 [(2,t158677),(5,t158678)])
theorem t121798_ok : checkTreeNode 11 72 11 [1,3,0,5,8,0,7,2,10,6] [] [] t121798 = true := by
  dsimp only [t121798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158676_ok,t158677_ok,t158678_ok]
  decide +kernel
def t121797 : CertTree := (.branch false t158673 [(2,t158674),(8,t158675)])
theorem t121797_ok : checkTreeNode 11 72 11 [1,3,0,5,8,10,7,2,0,6] [] [] t121797 = true := by
  dsimp only [t121797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158673_ok,t158674_ok,t158675_ok]
  decide +kernel
def t121796 : CertTree := (.conflictDup 1 3 3 5)
theorem t121796_ok : checkTreeNode 11 72 11 [1,3,10,5,8,0,7,2,0,6] [] [] t121796 = true := by
  decide +kernel
def t121795 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t121795_ok : checkTreeNode 11 72 11 [1,3,0,5,8,0,7,2,0,6] [10] [] t121795 = true := by
  decide +kernel
def t121794 : CertTree := (.conflictDup 5 7 8 10)
theorem t121794_ok : checkTreeNode 11 72 11 [1,3,0,5,8,7,9,2,10,6] [] [] t121794 = true := by
  decide +kernel
def t121793 : CertTree := (.conflictDup 1 4 5 8)
theorem t121793_ok : checkTreeNode 11 72 11 [1,3,10,5,8,7,9,2,0,6] [] [] t121793 = true := by
  decide +kernel
def t121792 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t121792_ok : checkTreeNode 11 72 11 [1,3,0,5,8,7,9,2,0,6] [10] [] t121792 = true := by
  decide +kernel
def t121791 : CertTree := (.advance 6 8 t158672)
theorem t121791_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,9,2,8,6] [] [] t121791 = true := by
  dsimp only [t121791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158672_ok]
  decide +kernel
def t121790 : CertTree := (.advance 7 9 t158671)
theorem t121790_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,8,2,9,6] [] [] t121790 = true := by
  dsimp only [t121790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158671_ok]
  decide +kernel
def t121789 : CertTree := (.branch false t158668 [(2,t158669),(8,t158670)])
theorem t121789_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,8,2,0,6] [] [] t121789 = true := by
  dsimp only [t121789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158668_ok,t158669_ok,t158670_ok]
  decide +kernel
def t121788 : CertTree := (.conflictDup 3 5 7 9)
theorem t121788_ok : checkTreeNode 11 72 11 [1,3,0,5,7,8,9,2,10,6] [] [] t121788 = true := by
  decide +kernel
def t121787 : CertTree := (.conflictDup 0 4 5 8)
theorem t121787_ok : checkTreeNode 11 72 11 [1,3,10,5,7,8,9,2,0,6] [] [] t121787 = true := by
  decide +kernel
def t121786 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t121786_ok : checkTreeNode 11 72 11 [1,3,0,5,7,8,9,2,0,6] [10] [] t121786 = true := by
  decide +kernel
def t121785 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t121785_ok : checkTreeNode 11 72 11 [1,3,0,5,0,10,9,2,6,7] [] [] t121785 = true := by
  decide +kernel
def t121784 : CertTree := (.conflictDup 3 5 7 10)
theorem t121784_ok : checkTreeNode 11 72 11 [1,3,0,5,10,0,9,2,6,7] [] [] t121784 = true := by
  decide +kernel
def t121783 : CertTree := (.conflictDup 1 3 8 10)
theorem t121783_ok : checkTreeNode 11 72 11 [1,3,10,5,0,0,9,2,6,7] [] [] t121783 = true := by
  decide +kernel
def t121782 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121782_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,9,2,6,7] [10] [] t121782 = true := by
  decide +kernel
def t121781 : CertTree := (.branch false t158665 [(2,t158666),(4,t158667)])
theorem t121781_ok : checkTreeNode 11 72 11 [1,3,0,5,0,9,10,2,6,7] [] [] t121781 = true := by
  dsimp only [t121781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158665_ok,t158666_ok,t158667_ok]
  decide +kernel
def t121780 : CertTree := (.conflictDup 3 5 7 10)
theorem t121780_ok : checkTreeNode 11 72 11 [1,3,0,5,10,9,0,2,6,7] [] [] t121780 = true := by
  decide +kernel
def t121779 : CertTree := (.conflictDup 1 3 8 10)
theorem t121779_ok : checkTreeNode 11 72 11 [1,3,10,5,0,9,0,2,6,7] [] [] t121779 = true := by
  decide +kernel
def t121778 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121778_ok : checkTreeNode 11 72 11 [1,3,0,5,0,9,0,2,6,7] [10] [] t121778 = true := by
  decide +kernel
def t121777 : CertTree := (.branch false t158662 [(2,t158663),(5,t158664)])
theorem t121777_ok : checkTreeNode 11 72 11 [1,3,0,5,9,0,10,2,6,7] [] [] t121777 = true := by
  dsimp only [t121777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158662_ok,t158663_ok,t158664_ok]
  decide +kernel
def t121776 : CertTree := (.branch false t158659 [(2,t158660),(6,t158661)])
theorem t121776_ok : checkTreeNode 11 72 11 [1,3,0,5,9,10,0,2,6,7] [] [] t121776 = true := by
  dsimp only [t121776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158659_ok,t158660_ok,t158661_ok]
  decide +kernel
def t121775 : CertTree := (.conflictDup 1 3 8 10)
theorem t121775_ok : checkTreeNode 11 72 11 [1,3,10,5,9,0,0,2,6,7] [] [] t121775 = true := by
  decide +kernel
def t121774 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t121774_ok : checkTreeNode 11 72 11 [1,3,0,5,9,0,0,2,6,7] [10] [] t121774 = true := by
  decide +kernel
def t121773 : CertTree := (.conflictDup 5 7 7 10)
theorem t121773_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,10,2,6,9] [] [] t121773 = true := by
  decide +kernel
def t121772 : CertTree := (.conflictDup 3 5 8 10)
theorem t121772_ok : checkTreeNode 11 72 11 [1,3,0,5,10,7,0,2,6,9] [] [] t121772 = true := by
  decide +kernel
def t121771 : CertTree := (.conflictDup 2 4 8 10)
theorem t121771_ok : checkTreeNode 11 72 11 [1,3,10,5,0,7,0,2,6,9] [] [] t121771 = true := by
  decide +kernel
def t121770 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121770_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,0,2,6,9] [10] [] t121770 = true := by
  decide +kernel
def t121769 : CertTree := (.conflictDup 4 6 8 10)
theorem t121769_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,0,2,6,10] [] [] t121769 = true := by
  decide +kernel
def t121768 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t121768_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,10,2,6,0] [] [] t121768 = true := by
  decide +kernel
def t121767 : CertTree := (.conflictDup 0 3 3 5)
theorem t121767_ok : checkTreeNode 11 72 11 [1,3,10,5,9,7,0,2,6,0] [] [] t121767 = true := by
  decide +kernel
def t121766 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t121766_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,0,2,6,0] [10] [] t121766 = true := by
  decide +kernel
def t121765 : CertTree := (.conflictDup 3 5 6 8)
theorem t121765_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,10,2,6,9] [] [] t121765 = true := by
  decide +kernel
def t121764 : CertTree := (.conflictDup 4 6 7 10)
theorem t121764_ok : checkTreeNode 11 72 11 [1,3,0,5,7,10,0,2,6,9] [] [] t121764 = true := by
  decide +kernel
def t121763 : CertTree := (.conflictDup 2 4 8 10)
theorem t121763_ok : checkTreeNode 11 72 11 [1,3,10,5,7,0,0,2,6,9] [] [] t121763 = true := by
  decide +kernel
def t121762 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t121762_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,0,2,6,9] [10] [] t121762 = true := by
  decide +kernel
def t121761 : CertTree := (.conflictDup 4 6 8 10)
theorem t121761_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,0,2,6,10] [] [] t121761 = true := by
  decide +kernel
def t121760 : CertTree := (.conflictDup 3 5 6 8)
theorem t121760_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,10,2,6,0] [] [] t121760 = true := by
  decide +kernel
def t121759 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t121759_ok : checkTreeNode 11 72 11 [1,3,10,5,7,9,0,2,6,0] [] [] t121759 = true := by
  decide +kernel
def t121758 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t121758_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,0,2,6,0] [10] [] t121758 = true := by
  decide +kernel
def t83156 : CertTree := (.conflictDup 5 7 8 10)
theorem t83156_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,9,2,8,7] [] [] t83156 = true := by
  decide +kernel
def t83155 : CertTree := (.advance 7 9 t121820)
theorem t83155_ok : checkTreeNode 11 72 10 [1,3,0,9,5,6,0,2,8,7] [] [] t83155 = true := by
  dsimp only [t83155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121820_ok]
  decide +kernel
def t83154 : CertTree := (.advance 7 9 t121819)
theorem t83154_ok : checkTreeNode 11 72 10 [1,3,9,0,5,6,0,2,8,7] [] [] t83154 = true := by
  dsimp only [t83154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121819_ok]
  decide +kernel
def t83153 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t83153_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,0,2,8,7] [9] [] t83153 = true := by
  decide +kernel
def t83152 : CertTree := (.conflictDup 4 6 7 9)
theorem t83152_ok : checkTreeNode 11 72 10 [1,3,0,8,5,6,0,2,9,7] [] [] t83152 = true := by
  decide +kernel
def t83151 : CertTree := (.conflictDup 4 6 6 8)
theorem t83151_ok : checkTreeNode 11 72 10 [1,3,0,8,5,6,9,2,0,7] [] [] t83151 = true := by
  decide +kernel
def t83150 : CertTree := (.conflictDup 0 3 3 5)
theorem t83150_ok : checkTreeNode 11 72 10 [1,3,9,8,5,6,0,2,0,7] [] [] t83150 = true := by
  decide +kernel
def t83149 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83149_ok : checkTreeNode 11 72 10 [1,3,0,8,5,6,0,2,0,7] [9] [] t83149 = true := by
  decide +kernel
def t83148 : CertTree := (.branch false t121815 [(2,t121816),(3,t121817),(6,t121818)])
theorem t83148_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,0,2,7,8] [] [] t83148 = true := by
  dsimp only [t83148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121815_ok,t121816_ok,t121817_ok,t121818_ok]
  decide +kernel
def t83147 : CertTree := (.conflictDup 3 5 6 8)
theorem t83147_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,9,2,8,7] [] [] t83147 = true := by
  decide +kernel
def t83146 : CertTree := (.advance 7 9 t121814)
theorem t83146_ok : checkTreeNode 11 72 10 [1,3,0,6,5,9,0,2,8,7] [] [] t83146 = true := by
  dsimp only [t83146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121814_ok]
  decide +kernel
def t83145 : CertTree := (.conflictDup 2 4 8 10)
theorem t83145_ok : checkTreeNode 11 72 10 [1,3,9,6,5,0,0,2,8,7] [] [] t83145 = true := by
  decide +kernel
def t83144 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t83144_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,0,2,8,7] [9] [] t83144 = true := by
  decide +kernel
def t83143 : CertTree := (.conflictDup 3 5 7 9)
theorem t83143_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,8,2,9,7] [] [] t83143 = true := by
  decide +kernel
def t83142 : CertTree := (.dual 13 [(1,p 0xa94940a49c4a4c2c418820c2),(1,p 0x54a4a0524e24418820c2)] [])
theorem t83142_ok : checkTreeNode 11 72 10 [1,3,0,6,5,9,8,2,0,7] [] [] t83142 = true := by
  decide +kernel
def t83141 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t83141_ok : checkTreeNode 11 72 10 [1,3,9,6,5,0,8,2,0,7] [] [] t83141 = true := by
  decide +kernel
def t83140 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t83140_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,8,2,0,7] [9] [] t83140 = true := by
  decide +kernel
def t83139 : CertTree := (.conflictDup 3 5 7 9)
theorem t83139_ok : checkTreeNode 11 72 10 [1,3,0,6,5,8,0,2,9,7] [] [] t83139 = true := by
  decide +kernel
def t83138 : CertTree := (.conflictDup 3 5 6 8)
theorem t83138_ok : checkTreeNode 11 72 10 [1,3,0,6,5,8,9,2,0,7] [] [] t83138 = true := by
  decide +kernel
def t83137 : CertTree := (.conflictDup 0 3 4 6)
theorem t83137_ok : checkTreeNode 11 72 10 [1,3,9,6,5,8,0,2,0,7] [] [] t83137 = true := by
  decide +kernel
def t83136 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83136_ok : checkTreeNode 11 72 10 [1,3,0,6,5,8,0,2,0,7] [9] [] t83136 = true := by
  decide +kernel
def t83135 : CertTree := (.branch false t121810 [(2,t121811),(5,t121812),(6,t121813)])
theorem t83135_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,0,2,7,8] [] [] t83135 = true := by
  dsimp only [t83135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121810_ok,t121811_ok,t121812_ok,t121813_ok]
  decide +kernel
def t83134 : CertTree := (.advance 0 3 t121809)
theorem t83134_ok : checkTreeNode 11 72 10 [1,3,6,0,5,8,0,2,0,7] [] [] t83134 = true := by
  dsimp only [t83134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121809_ok]
  decide +kernel
def t83133 : CertTree := (.advance 6 8 t121808)
theorem t83133_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,8,2,7,6] [] [] t83133 = true := by
  dsimp only [t83133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121808_ok]
  decide +kernel
def t83132 : CertTree := (.branch false t121804 [(2,t121805),(4,t121806),(6,t121807)])
theorem t83132_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,0,2,7,6] [] [] t83132 = true := by
  dsimp only [t83132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121804_ok,t121805_ok,t121806_ok,t121807_ok]
  decide +kernel
def t83131 : CertTree := (.advance 7 9 t121803)
theorem t83131_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,7,2,8,6] [] [] t83131 = true := by
  dsimp only [t83131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121803_ok]
  decide +kernel
def t83130 : CertTree := (.branch false t121799 [(2,t121800),(4,t121801),(8,t121802)])
theorem t83130_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,7,2,0,6] [] [] t83130 = true := by
  dsimp only [t83130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121799_ok,t121800_ok,t121801_ok,t121802_ok]
  decide +kernel
def t83129 : CertTree := (.branch false t121795 [(2,t121796),(5,t121797),(8,t121798)])
theorem t83129_ok : checkTreeNode 11 72 10 [1,3,0,5,8,0,7,2,0,6] [] [] t83129 = true := by
  dsimp only [t83129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121795_ok,t121796_ok,t121797_ok,t121798_ok]
  decide +kernel
def t83128 : CertTree := (.conflictDup 5 7 7 10)
theorem t83128_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,9,2,8,6] [] [] t83128 = true := by
  decide +kernel
def t83127 : CertTree := (.conflictDup 3 5 8 10)
theorem t83127_ok : checkTreeNode 11 72 10 [1,3,0,5,9,7,0,2,8,6] [] [] t83127 = true := by
  decide +kernel
def t83126 : CertTree := (.conflictDup 2 4 8 10)
theorem t83126_ok : checkTreeNode 11 72 10 [1,3,9,5,0,7,0,2,8,6] [] [] t83126 = true := by
  decide +kernel
def t83125 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83125_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,0,2,8,6] [9] [] t83125 = true := by
  decide +kernel
def t83124 : CertTree := (.conflictDup 5 7 8 10)
theorem t83124_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,8,2,9,6] [] [] t83124 = true := by
  decide +kernel
def t83123 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c2c418820c2)] [])
theorem t83123_ok : checkTreeNode 11 72 10 [1,3,0,5,9,7,8,2,0,6] [] [] t83123 = true := by
  decide +kernel
def t83122 : CertTree := (.conflictDup 1 4 5 8)
theorem t83122_ok : checkTreeNode 11 72 10 [1,3,9,5,0,7,8,2,0,6] [] [] t83122 = true := by
  decide +kernel
def t83121 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t83121_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,8,2,0,6] [9] [] t83121 = true := by
  decide +kernel
def t83120 : CertTree := (.conflictDup 4 6 8 10)
theorem t83120_ok : checkTreeNode 11 72 10 [1,3,0,5,8,7,0,2,9,6] [] [] t83120 = true := by
  decide +kernel
def t83119 : CertTree := (.branch false t121792 [(2,t121793),(8,t121794)])
theorem t83119_ok : checkTreeNode 11 72 10 [1,3,0,5,8,7,9,2,0,6] [] [] t83119 = true := by
  dsimp only [t83119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121792_ok,t121793_ok,t121794_ok]
  decide +kernel
def t83118 : CertTree := (.conflictDup 0 3 3 5)
theorem t83118_ok : checkTreeNode 11 72 10 [1,3,9,5,8,7,0,2,0,6] [] [] t83118 = true := by
  decide +kernel
def t83117 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83117_ok : checkTreeNode 11 72 10 [1,3,0,5,8,7,0,2,0,6] [9] [] t83117 = true := by
  decide +kernel
def t83116 : CertTree := (.advance 7 9 t121791)
theorem t83116_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,9,2,8,6] [] [] t83116 = true := by
  dsimp only [t83116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121791_ok]
  decide +kernel
def t83115 : CertTree := (.conflictDup 4 6 7 10)
theorem t83115_ok : checkTreeNode 11 72 10 [1,3,0,5,7,9,0,2,8,6] [] [] t83115 = true := by
  decide +kernel
def t83114 : CertTree := (.conflictDup 2 4 8 10)
theorem t83114_ok : checkTreeNode 11 72 10 [1,3,9,5,7,0,0,2,8,6] [] [] t83114 = true := by
  decide +kernel
def t83113 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t83113_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,0,2,8,6] [9] [] t83113 = true := by
  decide +kernel
def t83112 : CertTree := (.advance 6 8 t121790)
theorem t83112_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,8,2,9,6] [] [] t83112 = true := by
  dsimp only [t83112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121790_ok]
  decide +kernel
def t83111 : CertTree := (.advance 6 8 t121789)
theorem t83111_ok : checkTreeNode 11 72 10 [1,3,0,5,7,9,8,2,0,6] [] [] t83111 = true := by
  dsimp only [t83111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121789_ok]
  decide +kernel
def t83110 : CertTree := (.conflictDup 1 3 3 5)
theorem t83110_ok : checkTreeNode 11 72 10 [1,3,9,5,7,0,8,2,0,6] [] [] t83110 = true := by
  decide +kernel
def t83109 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t83109_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,8,2,0,6] [9] [] t83109 = true := by
  decide +kernel
def t83108 : CertTree := (.conflictDup 4 6 8 10)
theorem t83108_ok : checkTreeNode 11 72 10 [1,3,0,5,7,8,0,2,9,6] [] [] t83108 = true := by
  decide +kernel
def t83107 : CertTree := (.branch false t121786 [(2,t121787),(8,t121788)])
theorem t83107_ok : checkTreeNode 11 72 10 [1,3,0,5,7,8,9,2,0,6] [] [] t83107 = true := by
  dsimp only [t83107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121786_ok,t121787_ok,t121788_ok]
  decide +kernel
def t83106 : CertTree := (.conflictDup 1 3 3 5)
theorem t83106_ok : checkTreeNode 11 72 10 [1,3,9,5,7,8,0,2,0,6] [] [] t83106 = true := by
  decide +kernel
def t83105 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83105_ok : checkTreeNode 11 72 10 [1,3,0,5,7,8,0,2,0,6] [9] [] t83105 = true := by
  decide +kernel
def t83104 : CertTree := (.branch false t121782 [(2,t121783),(4,t121784),(5,t121785)])
theorem t83104_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,9,2,6,7] [] [] t83104 = true := by
  dsimp only [t83104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121782_ok,t121783_ok,t121784_ok,t121785_ok]
  decide +kernel
def t83103 : CertTree := (.branch false t121778 [(2,t121779),(4,t121780),(6,t121781)])
theorem t83103_ok : checkTreeNode 11 72 10 [1,3,0,5,0,9,0,2,6,7] [] [] t83103 = true := by
  dsimp only [t83103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121778_ok,t121779_ok,t121780_ok,t121781_ok]
  decide +kernel
def t83102 : CertTree := (.branch false t121774 [(2,t121775),(5,t121776),(6,t121777)])
theorem t83102_ok : checkTreeNode 11 72 10 [1,3,0,5,9,0,0,2,6,7] [] [] t83102 = true := by
  dsimp only [t83102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121774_ok,t121775_ok,t121776_ok,t121777_ok]
  decide +kernel
def t83101 : CertTree := (.conflictDup 0 3 8 10)
theorem t83101_ok : checkTreeNode 11 72 10 [1,3,9,5,0,0,0,2,6,7] [] [] t83101 = true := by
  decide +kernel
def t83100 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t83100_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,0,2,6,7] [9] [] t83100 = true := by
  decide +kernel
def t83099 : CertTree := (.branch false t121770 [(2,t121771),(4,t121772),(6,t121773)])
theorem t83099_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,0,2,6,9] [] [] t83099 = true := by
  dsimp only [t83099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121770_ok,t121771_ok,t121772_ok,t121773_ok]
  decide +kernel
def t83098 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t83098_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,9,2,6,0] [] [] t83098 = true := by
  decide +kernel
def t83097 : CertTree := (.branch false t121766 [(2,t121767),(6,t121768),(9,t121769)])
theorem t83097_ok : checkTreeNode 11 72 10 [1,3,0,5,9,7,0,2,6,0] [] [] t83097 = true := by
  dsimp only [t83097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121766_ok,t121767_ok,t121768_ok,t121769_ok]
  decide +kernel
def t83096 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t83096_ok : checkTreeNode 11 72 10 [1,3,9,5,0,7,0,2,6,0] [] [] t83096 = true := by
  decide +kernel
def t83095 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t83095_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,0,2,6,0] [9] [] t83095 = true := by
  decide +kernel
def t83094 : CertTree := (.branch false t121762 [(2,t121763),(5,t121764),(6,t121765)])
theorem t83094_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,0,2,6,9] [] [] t83094 = true := by
  dsimp only [t83094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121762_ok,t121763_ok,t121764_ok,t121765_ok]
  decide +kernel
def t83093 : CertTree := (.dual 9999 [(435,p 0xa94a48a520528e4c931441882c518828c2),(869,p 0xa94a48a520528e44731431882c418820c2)] [])
theorem t83093_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,9,2,6,0] [] [] t83093 = true := by
  decide +kernel
def t83092 : CertTree := (.branch false t121758 [(2,t121759),(6,t121760),(9,t121761)])
theorem t83092_ok : checkTreeNode 11 72 10 [1,3,0,5,7,9,0,2,6,0] [] [] t83092 = true := by
  dsimp only [t83092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121758_ok,t121759_ok,t121760_ok,t121761_ok]
  decide +kernel
def t83091 : CertTree := (.conflictDup 1 3 3 5)
theorem t83091_ok : checkTreeNode 11 72 10 [1,3,9,5,7,0,0,2,6,0] [] [] t83091 = true := by
  decide +kernel
def t83090 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t83090_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,0,2,6,0] [9] [] t83090 = true := by
  decide +kernel
def t49118 : CertTree := (.branch false t83153 [(2,t83154),(3,t83155),(6,t83156)])
theorem t49118_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,0,2,8,7] [] [] t49118 = true := by
  dsimp only [t49118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83153_ok,t83154_ok,t83155_ok,t83156_ok]
  decide +kernel
def t49117 : CertTree := (.dual 4 [(1,p 0xa94940d24318818c2)] [])
theorem t49117_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,8,2,0,7] [] [] t49117 = true := by
  decide +kernel
def t49116 : CertTree := (.branch false t83149 [(2,t83150),(6,t83151),(8,t83152)])
theorem t49116_ok : checkTreeNode 11 72 9 [1,3,0,8,5,6,0,2,0,7] [] [] t49116 = true := by
  dsimp only [t49116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83149_ok,t83150_ok,t83151_ok,t83152_ok]
  decide +kernel
def t49115 : CertTree := (.conflictDup 1 3 4 6)
theorem t49115_ok : checkTreeNode 11 72 9 [1,3,8,0,5,6,0,2,0,7] [] [] t49115 = true := by
  decide +kernel
def t49114 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t49114_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,0,2,0,7] [8] [] t49114 = true := by
  decide +kernel
def t49113 : CertTree := (.advance 7 9 t83148)
theorem t49113_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,0,2,7,8] [] [] t49113 = true := by
  dsimp only [t49113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83148_ok]
  decide +kernel
def t49112 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t49112_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,8,2,7,0] [] [] t49112 = true := by
  decide +kernel
def t49111 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a92730939441c834618830c2),(6667,p 0x5294)] [])
theorem t49111_ok : checkTreeNode 11 72 9 [1,3,0,8,5,6,0,2,7,0] [] [] t49111 = true := by
  decide +kernel
def t49110 : CertTree := (.conflictDup 1 3 4 6)
theorem t49110_ok : checkTreeNode 11 72 9 [1,3,8,0,5,6,0,2,7,0] [] [] t49110 = true := by
  decide +kernel
def t49109 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t49109_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,0,2,7,0] [8] [] t49109 = true := by
  decide +kernel
def t49108 : CertTree := (.branch false t83144 [(2,t83145),(5,t83146),(6,t83147)])
theorem t49108_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,0,2,8,7] [] [] t49108 = true := by
  dsimp only [t49108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83144_ok,t83145_ok,t83146_ok,t83147_ok]
  decide +kernel
def t49107 : CertTree := (.branch false t83140 [(2,t83141),(5,t83142),(8,t83143)])
theorem t49107_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,8,2,0,7] [] [] t49107 = true := by
  dsimp only [t49107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83140_ok,t83141_ok,t83142_ok,t83143_ok]
  decide +kernel
def t49106 : CertTree := (.branch false t83136 [(2,t83137),(6,t83138),(8,t83139)])
theorem t49106_ok : checkTreeNode 11 72 9 [1,3,0,6,5,8,0,2,0,7] [] [] t49106 = true := by
  dsimp only [t49106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83136_ok,t83137_ok,t83138_ok,t83139_ok]
  decide +kernel
def t49105 : CertTree := (.conflictDup 1 3 3 5)
theorem t49105_ok : checkTreeNode 11 72 9 [1,3,8,6,5,0,0,2,0,7] [] [] t49105 = true := by
  decide +kernel
def t49104 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t49104_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,0,2,0,7] [8] [] t49104 = true := by
  decide +kernel
def t49103 : CertTree := (.advance 7 9 t83135)
theorem t49103_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,0,2,7,8] [] [] t49103 = true := by
  dsimp only [t49103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83135_ok]
  decide +kernel
def t49102 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t49102_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,8,2,7,0] [] [] t49102 = true := by
  decide +kernel
def t49101 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a92730939441c834618830c2),(6667,p 0x5294)] [])
theorem t49101_ok : checkTreeNode 11 72 9 [1,3,0,6,5,8,0,2,7,0] [] [] t49101 = true := by
  decide +kernel
def t49100 : CertTree := (.conflictDup 1 3 3 5)
theorem t49100_ok : checkTreeNode 11 72 9 [1,3,8,6,5,0,0,2,7,0] [] [] t49100 = true := by
  decide +kernel
def t49099 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t49099_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,0,2,7,0] [8] [] t49099 = true := by
  decide +kernel
def t49098 : CertTree := (.conflictDup 0 3 7 9)
theorem t49098_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,0,2,8,7] [] [] t49098 = true := by
  decide +kernel
def t49097 : CertTree := (.conflictDup 0 3 6 8)
theorem t49097_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,8,2,0,7] [] [] t49097 = true := by
  decide +kernel
def t49096 : CertTree := (.advance 1 3 t83134)
theorem t49096_ok : checkTreeNode 11 72 9 [1,3,6,0,5,8,0,2,0,7] [] [] t49096 = true := by
  dsimp only [t49096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83134_ok]
  decide +kernel
def t49095 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t49095_ok : checkTreeNode 11 72 9 [1,3,6,8,5,0,0,2,0,7] [] [] t49095 = true := by
  decide +kernel
def t49094 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t49094_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,0,2,0,7] [8] [] t49094 = true := by
  decide +kernel
def t49093 : CertTree := (.advance 7 9 t83133)
theorem t49093_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,8,2,7,6] [] [] t49093 = true := by
  dsimp only [t49093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83133_ok]
  decide +kernel
def t49092 : CertTree := (.advance 7 9 t83132)
theorem t49092_ok : checkTreeNode 11 72 9 [1,3,0,5,0,8,0,2,7,6] [] [] t49092 = true := by
  dsimp only [t49092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83132_ok]
  decide +kernel
def t49091 : CertTree := (.conflictDup 3 5 8 10)
theorem t49091_ok : checkTreeNode 11 72 9 [1,3,0,5,8,0,0,2,7,6] [] [] t49091 = true := by
  decide +kernel
def t49090 : CertTree := (.conflictDup 2 4 8 10)
theorem t49090_ok : checkTreeNode 11 72 9 [1,3,8,5,0,0,0,2,7,6] [] [] t49090 = true := by
  decide +kernel
def t49089 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t49089_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,0,2,7,6] [8] [] t49089 = true := by
  decide +kernel
def t49088 : CertTree := (.advance 6 8 t83131)
theorem t49088_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,7,2,8,6] [] [] t49088 = true := by
  dsimp only [t49088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83131_ok]
  decide +kernel
def t49087 : CertTree := (.advance 6 8 t83130)
theorem t49087_ok : checkTreeNode 11 72 9 [1,3,0,5,0,8,7,2,0,6] [] [] t49087 = true := by
  dsimp only [t49087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83130_ok]
  decide +kernel
def t49086 : CertTree := (.advance 6 8 t83129)
theorem t49086_ok : checkTreeNode 11 72 9 [1,3,0,5,8,0,7,2,0,6] [] [] t49086 = true := by
  dsimp only [t49086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83129_ok]
  decide +kernel
def t49085 : CertTree := (.dual 9999 [(833,p 0x54a4a0524e44f18a40a51852882942),(1111,p 0xa92940949c8962948),(556,p 0x94a48962948)] [])
theorem t49085_ok : checkTreeNode 11 72 9 [1,3,8,5,0,0,7,2,0,6] [] [] t49085 = true := by
  decide +kernel
def t49084 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t49084_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,7,2,0,6] [8] [] t49084 = true := by
  decide +kernel
def t49083 : CertTree := (.branch false t83125 [(2,t83126),(4,t83127),(6,t83128)])
theorem t49083_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,0,2,8,6] [] [] t49083 = true := by
  dsimp only [t49083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83125_ok,t83126_ok,t83127_ok,t83128_ok]
  decide +kernel
def t49082 : CertTree := (.branch false t83121 [(2,t83122),(4,t83123),(8,t83124)])
theorem t49082_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,8,2,0,6] [] [] t49082 = true := by
  dsimp only [t49082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83121_ok,t83122_ok,t83123_ok,t83124_ok]
  decide +kernel
def t49081 : CertTree := (.branch false t83117 [(2,t83118),(6,t83119),(8,t83120)])
theorem t49081_ok : checkTreeNode 11 72 9 [1,3,0,5,8,7,0,2,0,6] [] [] t49081 = true := by
  dsimp only [t49081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83117_ok,t83118_ok,t83119_ok,t83120_ok]
  decide +kernel
def t49080 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc3462902946),(833,p 0x2a5250448398314a)] [])
theorem t49080_ok : checkTreeNode 11 72 9 [1,3,8,5,0,7,0,2,0,6] [] [] t49080 = true := by
  decide +kernel
def t49079 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t49079_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,0,2,0,6] [8] [] t49079 = true := by
  decide +kernel
def t49078 : CertTree := (.branch false t83113 [(2,t83114),(5,t83115),(6,t83116)])
theorem t49078_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,0,2,8,6] [] [] t49078 = true := by
  dsimp only [t49078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83113_ok,t83114_ok,t83115_ok,t83116_ok]
  decide +kernel
def t49077 : CertTree := (.branch false t83109 [(2,t83110),(5,t83111),(8,t83112)])
theorem t49077_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,8,2,0,6] [] [] t49077 = true := by
  dsimp only [t49077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83109_ok,t83110_ok,t83111_ok,t83112_ok]
  decide +kernel
def t49076 : CertTree := (.branch false t83105 [(2,t83106),(6,t83107),(8,t83108)])
theorem t49076_ok : checkTreeNode 11 72 9 [1,3,0,5,7,8,0,2,0,6] [] [] t49076 = true := by
  dsimp only [t49076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83105_ok,t83106_ok,t83107_ok,t83108_ok]
  decide +kernel
def t49075 : CertTree := (.conflictDup 0 3 3 5)
theorem t49075_ok : checkTreeNode 11 72 9 [1,3,8,5,7,0,0,2,0,6] [] [] t49075 = true := by
  decide +kernel
def t49074 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t49074_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,0,2,0,6] [8] [] t49074 = true := by
  decide +kernel
def t49073 : CertTree := (.branch false t83100 [(2,t83101),(4,t83102),(5,t83103),(6,t83104)])
theorem t49073_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,0,2,6,7] [] [] t49073 = true := by
  dsimp only [t49073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83100_ok,t83101_ok,t83102_ok,t83103_ok,t83104_ok]
  decide +kernel
def t49072 : CertTree := (.branch false t83095 [(2,t83096),(4,t83097),(6,t83098),(9,t83099)])
theorem t49072_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,0,2,6,0] [] [] t49072 = true := by
  dsimp only [t49072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83095_ok,t83096_ok,t83097_ok,t83098_ok,t83099_ok]
  decide +kernel
def t49071 : CertTree := (.branch false t83090 [(2,t83091),(5,t83092),(6,t83093),(9,t83094)])
theorem t49071_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,0,2,6,0] [] [] t49071 = true := by
  dsimp only [t49071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83090_ok,t83091_ok,t83092_ok,t83093_ok,t83094_ok]
  decide +kernel
def t24902 : CertTree := (.branch false t49114 [(2,t49115),(3,t49116),(6,t49117),(8,t49118)])
theorem t24902_ok : checkTreeNode 11 72 8 [1,3,0,0,5,6,0,2,0,7] [] [] t24902 = true := by
  dsimp only [t24902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49114_ok,t49115_ok,t49116_ok,t49117_ok,t49118_ok]
  decide +kernel
def t24901 : CertTree := (.branch false t49109 [(2,t49110),(3,t49111),(6,t49112),(9,t49113)])
theorem t24901_ok : checkTreeNode 11 72 8 [1,3,0,0,5,6,0,2,7,0] [] [] t24901 = true := by
  dsimp only [t24901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49109_ok,t49110_ok,t49111_ok,t49112_ok,t49113_ok]
  decide +kernel
def t24900 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t24900_ok : checkTreeNode 11 72 8 [1,3,0,0,5,6,7,2,0,0] [] [] t24900 = true := by
  decide +kernel
def t24899 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t24899_ok : checkTreeNode 11 72 8 [1,3,0,7,5,6,0,2,0,0] [] [] t24899 = true := by
  decide +kernel
def t24898 : CertTree := (.conflictDup 0 3 4 6)
theorem t24898_ok : checkTreeNode 11 72 8 [1,3,7,0,5,6,0,2,0,0] [] [] t24898 = true := by
  decide +kernel
def t24897 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t24897_ok : checkTreeNode 11 72 8 [1,3,0,0,5,6,0,2,0,0] [7] [] t24897 = true := by
  decide +kernel
def t24896 : CertTree := (.branch false t49104 [(2,t49105),(5,t49106),(6,t49107),(8,t49108)])
theorem t24896_ok : checkTreeNode 11 72 8 [1,3,0,6,5,0,0,2,0,7] [] [] t24896 = true := by
  dsimp only [t24896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49104_ok,t49105_ok,t49106_ok,t49107_ok,t49108_ok]
  decide +kernel
def t24895 : CertTree := (.branch false t49099 [(2,t49100),(5,t49101),(6,t49102),(9,t49103)])
theorem t24895_ok : checkTreeNode 11 72 8 [1,3,0,6,5,0,0,2,7,0] [] [] t24895 = true := by
  dsimp only [t24895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49099_ok,t49100_ok,t49101_ok,t49102_ok,t49103_ok]
  decide +kernel
def t24894 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(1,p 0xaa64a50)] [])
theorem t24894_ok : checkTreeNode 11 72 8 [1,3,0,6,5,0,7,2,0,0] [] [] t24894 = true := by
  decide +kernel
def t24893 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t24893_ok : checkTreeNode 11 72 8 [1,3,0,6,5,7,0,2,0,0] [] [] t24893 = true := by
  decide +kernel
def t24892 : CertTree := (.conflictDup 0 3 3 5)
theorem t24892_ok : checkTreeNode 11 72 8 [1,3,7,6,5,0,0,2,0,0] [] [] t24892 = true := by
  decide +kernel
def t24891 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t24891_ok : checkTreeNode 11 72 8 [1,3,0,6,5,0,0,2,0,0] [7] [] t24891 = true := by
  decide +kernel
def t24890 : CertTree := (.branch false t49094 [(3,t49095),(5,t49096),(6,t49097),(8,t49098)])
theorem t24890_ok : checkTreeNode 11 72 8 [1,3,6,0,5,0,0,2,0,7] [] [] t24890 = true := by
  dsimp only [t24890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49094_ok,t49095_ok,t49096_ok,t49097_ok,t49098_ok]
  decide +kernel
def t24889 : CertTree := (.conflictDup 1 3 7 9)
theorem t24889_ok : checkTreeNode 11 72 8 [1,3,6,0,5,0,0,2,7,0] [] [] t24889 = true := by
  decide +kernel
def t24888 : CertTree := (.conflictDup 1 3 6 8)
theorem t24888_ok : checkTreeNode 11 72 8 [1,3,6,0,5,0,7,2,0,0] [] [] t24888 = true := by
  decide +kernel
def t24887 : CertTree := (.dual 10003 [(667,p 0x1554a4a0990730839468c41852082902),(2666,p 0x2a992940839c2108),(667,p 0x154c94a02108)] [])
theorem t24887_ok : checkTreeNode 11 72 8 [1,3,6,0,5,7,0,2,0,0] [] [] t24887 = true := by
  decide +kernel
def t24886 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873103186),(2,p 0x2aa9494154473143188),(2,p 0x1554a4a079e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t24886_ok : checkTreeNode 11 72 8 [1,3,6,7,5,0,0,2,0,0] [] [] t24886 = true := by
  decide +kernel
def t24885 : CertTree := (.dual 30 [(1,p 0x2aa94941554831478c41852082902),(2,p 0x2aa94941544731468a41842082102),(2,p 0x2aa94940f3c63142908),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t24885_ok : checkTreeNode 11 72 8 [1,3,6,0,5,0,0,2,0,0] [7] [] t24885 = true := by
  decide +kernel
def t24884 : CertTree := (.branch false t49089 [(2,t49090),(4,t49091),(5,t49092),(6,t49093)])
theorem t24884_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,0,2,7,6] [] [] t24884 = true := by
  dsimp only [t24884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49089_ok,t49090_ok,t49091_ok,t49092_ok,t49093_ok]
  decide +kernel
def t24883 : CertTree := (.branch false t49084 [(2,t49085),(4,t49086),(5,t49087),(8,t49088)])
theorem t24883_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,7,2,0,6] [] [] t24883 = true := by
  dsimp only [t24883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49084_ok,t49085_ok,t49086_ok,t49087_ok,t49088_ok]
  decide +kernel
def t24882 : CertTree := (.branch false t49079 [(2,t49080),(4,t49081),(6,t49082),(8,t49083)])
theorem t24882_ok : checkTreeNode 11 72 8 [1,3,0,5,0,7,0,2,0,6] [] [] t24882 = true := by
  dsimp only [t24882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49079_ok,t49080_ok,t49081_ok,t49082_ok,t49083_ok]
  decide +kernel
def t24881 : CertTree := (.branch false t49074 [(2,t49075),(5,t49076),(6,t49077),(8,t49078)])
theorem t24881_ok : checkTreeNode 11 72 8 [1,3,0,5,7,0,0,2,0,6] [] [] t24881 = true := by
  dsimp only [t24881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49074_ok,t49075_ok,t49076_ok,t49077_ok,t49078_ok]
  decide +kernel
def t24880 : CertTree := (.dual 5 [(1,p 0x2a52504d13462902946)] [])
theorem t24880_ok : checkTreeNode 11 72 8 [1,3,7,5,0,0,0,2,0,6] [] [] t24880 = true := by
  decide +kernel
def t24879 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t24879_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,0,2,0,6] [7] [] t24879 = true := by
  decide +kernel
def t24878 : CertTree := (.advance 7 9 t49073)
theorem t24878_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,0,2,6,7] [] [] t24878 = true := by
  dsimp only [t24878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49073_ok]
  decide +kernel
def t24877 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c99e294824418820c2),(3333,p 0xa528294a)] [])
theorem t24877_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,7,2,6,0] [] [] t24877 = true := by
  decide +kernel
def t24876 : CertTree := (.advance 7 9 t49072)
theorem t24876_ok : checkTreeNode 11 72 8 [1,3,0,5,0,7,0,2,6,0] [] [] t24876 = true := by
  dsimp only [t24876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49072_ok]
  decide +kernel
def t24875 : CertTree := (.advance 7 9 t49071)
theorem t24875_ok : checkTreeNode 11 72 8 [1,3,0,5,7,0,0,2,6,0] [] [] t24875 = true := by
  dsimp only [t24875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49071_ok]
  decide +kernel
def t24874 : CertTree := (.dual 30 [(1,p 0x15294914a4155511ca40c51852882942),(2,p 0x54a52452905513c62902946),(2,p 0x2a529229481e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t24874_ok : checkTreeNode 11 72 8 [1,3,7,5,0,0,0,2,6,0] [] [] t24874 = true := by
  decide +kernel
def t24873 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t24873_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,0,2,6,0] [7] [] t24873 = true := by
  decide +kernel
def t10028 : CertTree := (.branch false t24897 [(2,t24898),(3,t24899),(6,t24900),(8,t24901),(9,t24902)])
theorem t10028_ok : checkTreeNode 11 72 7 [1,3,0,0,5,6,0,2,0,0] [] [] t10028 = true := by
  dsimp only [t10028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24897_ok,t24898_ok,t24899_ok,t24900_ok,t24901_ok,t24902_ok]
  decide +kernel
def t10027 : CertTree := (.branch false t24891 [(2,t24892),(5,t24893),(6,t24894),(8,t24895),(9,t24896)])
theorem t10027_ok : checkTreeNode 11 72 7 [1,3,0,6,5,0,0,2,0,0] [] [] t10027 = true := by
  dsimp only [t10027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24891_ok,t24892_ok,t24893_ok,t24894_ok,t24895_ok,t24896_ok]
  decide +kernel
def t10026 : CertTree := (.branch false t24885 [(3,t24886),(5,t24887),(6,t24888),(8,t24889),(9,t24890)])
theorem t10026_ok : checkTreeNode 11 72 7 [1,3,6,0,5,0,0,2,0,0] [] [] t10026 = true := by
  dsimp only [t10026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24885_ok,t24886_ok,t24887_ok,t24888_ok,t24889_ok,t24890_ok]
  decide +kernel
def t10025 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t10025_ok : checkTreeNode 11 72 7 [1,3,0,0,5,0,0,2,0,0] [6] [] t10025 = true := by
  decide +kernel
def t10024 : CertTree := (.branch false t24879 [(2,t24880),(4,t24881),(5,t24882),(6,t24883),(8,t24884)])
theorem t10024_ok : checkTreeNode 11 72 7 [1,3,0,5,0,0,0,2,0,6] [] [] t10024 = true := by
  dsimp only [t10024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24879_ok,t24880_ok,t24881_ok,t24882_ok,t24883_ok,t24884_ok]
  decide +kernel
def t10023 : CertTree := (.branch false t24873 [(2,t24874),(4,t24875),(5,t24876),(6,t24877),(9,t24878)])
theorem t10023_ok : checkTreeNode 11 72 7 [1,3,0,5,0,0,0,2,6,0] [] [] t10023 = true := by
  dsimp only [t10023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24873_ok,t24874_ok,t24875_ok,t24876_ok,t24877_ok,t24878_ok]
  decide +kernel
end Pure11L72
