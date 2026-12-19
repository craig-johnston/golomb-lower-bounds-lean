import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230019 : CertTree := (.conflictDup 1 5 6 10)
theorem t230019_ok : checkTreeNode 11 72 18 [1,3,9,7,11,10,5,17,6,2] [14] [] t230019 = true := by
  decide +kernel
def t230018 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230018_ok : checkTreeNode 11 72 18 [1,3,9,7,11,10,5,0,6,2] [17,14] [] t230018 = true := by
  decide +kernel
def t229052 : CertTree := (.conflictDup 0 4 7 10)
theorem t229052_ok : checkTreeNode 11 72 17 [1,3,11,9,10,7,5,16,6,2] [13] [] t229052 = true := by
  decide +kernel
def t229051 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229051_ok : checkTreeNode 11 72 17 [1,3,11,9,10,7,5,0,6,2] [16,13] [] t229051 = true := by
  decide +kernel
def t229050 : CertTree := (.conflictDup 0 4 7 10)
theorem t229050_ok : checkTreeNode 11 72 17 [1,3,9,11,7,10,5,16,6,2] [14] [] t229050 = true := by
  decide +kernel
def t229049 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229049_ok : checkTreeNode 11 72 17 [1,3,9,11,7,10,5,0,6,2] [16,14] [] t229049 = true := by
  decide +kernel
def t229048 : CertTree := (.branch false t230018 [(7,t230019)])
theorem t229048_ok : checkTreeNode 11 72 17 [1,3,9,7,11,10,5,0,6,2] [14] [] t229048 = true := by
  dsimp only [t229048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230018_ok,t230019_ok]
  decide +kernel
def t226836 : CertTree := (.branch false t229051 [(7,t229052)])
theorem t226836_ok : checkTreeNode 11 72 16 [1,3,11,9,10,7,5,0,6,2] [13] [] t226836 = true := by
  dsimp only [t226836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229051_ok,t229052_ok]
  decide +kernel
def t226835 : CertTree := (.branch false t229049 [(7,t229050)])
theorem t226835_ok : checkTreeNode 11 72 16 [1,3,9,11,7,10,5,0,6,2] [14] [] t226835 = true := by
  dsimp only [t226835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229049_ok,t229050_ok]
  decide +kernel
def t226834 : CertTree := (.advance 2 4 t229048)
theorem t226834_ok : checkTreeNode 11 72 16 [1,3,9,7,11,10,5,0,6,2] [14] [] t226834 = true := by
  dsimp only [t226834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229048_ok]
  decide +kernel
def t222587 : CertTree := (.conflictDup 0 3 6 9)
theorem t222587_ok : checkTreeNode 11 72 15 [1,3,14,9,10,11,5,7,6,2] [] [] t222587 = true := by
  decide +kernel
def t222586 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t222586_ok : checkTreeNode 11 72 15 [1,3,0,9,10,11,5,7,6,2] [14] [] t222586 = true := by
  decide +kernel
def t222585 : CertTree := (.advance 0 3 t226836)
theorem t222585_ok : checkTreeNode 11 72 15 [1,3,11,9,10,7,5,0,6,2] [13] [] t222585 = true := by
  dsimp only [t222585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226836_ok]
  decide +kernel
def t222584 : CertTree := (.conflictDup 2 4 7 10)
theorem t222584_ok : checkTreeNode 11 72 15 [1,3,13,9,11,7,5,14,6,2] [10] [] t222584 = true := by
  decide +kernel
def t222583 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222583_ok : checkTreeNode 11 72 15 [1,3,13,9,11,7,5,0,6,2] [14,10] [] t222583 = true := by
  decide +kernel
def t222582 : CertTree := (.conflictDup 4 7 7 10)
theorem t222582_ok : checkTreeNode 11 72 15 [1,3,9,11,7,10,5,14,6,2] [] [] t222582 = true := by
  decide +kernel
def t222581 : CertTree := (.advance 5 7 t226835)
theorem t222581_ok : checkTreeNode 11 72 15 [1,3,9,11,7,10,5,0,6,2] [14] [] t222581 = true := by
  dsimp only [t222581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226835_ok]
  decide +kernel
def t222580 : CertTree := (.conflictDup 0 4 7 9)
theorem t222580_ok : checkTreeNode 11 72 15 [1,3,9,7,11,10,5,14,6,2] [] [] t222580 = true := by
  decide +kernel
def t222579 : CertTree := (.advance 5 7 t226834)
theorem t222579_ok : checkTreeNode 11 72 15 [1,3,9,7,11,10,5,0,6,2] [14] [] t222579 = true := by
  dsimp only [t222579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226834_ok]
  decide +kernel
def t212658 : CertTree := (.branch false t222586 [(2,t222587)])
theorem t212658_ok : checkTreeNode 11 72 14 [1,3,0,9,10,11,5,7,6,2] [] [] t212658 = true := by
  dsimp only [t212658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222586_ok,t222587_ok]
  decide +kernel
def t212657 : CertTree := (.conflictDup 4 7 7 10)
theorem t212657_ok : checkTreeNode 11 72 14 [1,3,0,10,9,7,5,13,6,2] [11] [] t212657 = true := by
  decide +kernel
def t212656 : CertTree := (.conflictDup 1 3 4 6)
theorem t212656_ok : checkTreeNode 11 72 14 [1,3,13,10,9,7,5,0,6,2] [11] [] t212656 = true := by
  decide +kernel
def t212655 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212655_ok : checkTreeNode 11 72 14 [1,3,0,10,9,7,5,0,6,2] [13,11] [] t212655 = true := by
  decide +kernel
def t212654 : CertTree := (.conflictDup 4 7 7 10)
theorem t212654_ok : checkTreeNode 11 72 14 [1,3,0,11,9,7,5,13,6,2] [10] [] t212654 = true := by
  decide +kernel
def t212653 : CertTree := (.conflictDup 1 3 4 6)
theorem t212653_ok : checkTreeNode 11 72 14 [1,3,13,11,9,7,5,0,6,2] [10] [] t212653 = true := by
  decide +kernel
def t212652 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212652_ok : checkTreeNode 11 72 14 [1,3,0,11,9,7,5,0,6,2] [13,10] [] t212652 = true := by
  decide +kernel
def t212651 : CertTree := (.conflictDup 3 5 7 9)
theorem t212651_ok : checkTreeNode 11 72 14 [1,3,11,9,10,7,5,13,6,2] [] [] t212651 = true := by
  decide +kernel
def t212650 : CertTree := (.advance 1 3 t222585)
theorem t212650_ok : checkTreeNode 11 72 14 [1,3,11,9,10,7,5,0,6,2] [13] [] t212650 = true := by
  dsimp only [t212650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222585_ok]
  decide +kernel
def t212649 : CertTree := (.conflictDup 3 5 7 9)
theorem t212649_ok : checkTreeNode 11 72 14 [1,3,0,9,10,7,5,13,6,2] [11] [] t212649 = true := by
  decide +kernel
def t212648 : CertTree := (.conflictDup 2 4 4 7)
theorem t212648_ok : checkTreeNode 11 72 14 [1,3,13,9,10,7,5,0,6,2] [11] [] t212648 = true := by
  decide +kernel
def t212647 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212647_ok : checkTreeNode 11 72 14 [1,3,0,9,10,7,5,0,6,2] [13,11] [] t212647 = true := by
  decide +kernel
def t212646 : CertTree := (.conflictDup 4 6 6 8)
theorem t212646_ok : checkTreeNode 11 72 14 [1,3,0,9,11,7,5,13,6,2] [10] [] t212646 = true := by
  decide +kernel
def t212645 : CertTree := (.branch false t222583 [(7,t222584)])
theorem t212645_ok : checkTreeNode 11 72 14 [1,3,13,9,11,7,5,0,6,2] [10] [] t212645 = true := by
  dsimp only [t212645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222583_ok,t222584_ok]
  decide +kernel
def t212644 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212644_ok : checkTreeNode 11 72 14 [1,3,0,9,11,7,5,0,6,2] [13,10] [] t212644 = true := by
  decide +kernel
def t212643 : CertTree := (.branch false t222581 [(7,t222582)])
theorem t212643_ok : checkTreeNode 11 72 14 [1,3,9,11,7,10,5,0,6,2] [] [] t212643 = true := by
  dsimp only [t212643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222581_ok,t222582_ok]
  decide +kernel
def t212642 : CertTree := (.conflictDup 2 4 7 9)
theorem t212642_ok : checkTreeNode 11 72 14 [1,3,12,7,11,9,5,13,6,2] [10] [] t212642 = true := by
  decide +kernel
def t212641 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t212641_ok : checkTreeNode 11 72 14 [1,3,12,7,11,9,5,0,6,2] [13,10] [] t212641 = true := by
  decide +kernel
def t212640 : CertTree := (.conflictDup 2 4 7 10)
theorem t212640_ok : checkTreeNode 11 72 14 [1,3,13,7,9,10,5,12,6,2] [11] [] t212640 = true := by
  decide +kernel
def t212639 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212639_ok : checkTreeNode 11 72 14 [1,3,0,7,9,10,5,12,6,2] [13,11] [] t212639 = true := by
  decide +kernel
def t212638 : CertTree := (.branch false t222579 [(7,t222580)])
theorem t212638_ok : checkTreeNode 11 72 14 [1,3,9,7,11,10,5,0,6,2] [] [] t212638 = true := by
  dsimp only [t212638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222579_ok,t222580_ok]
  decide +kernel
def t193023 : CertTree := (.advance 7 9 t212658)
theorem t193023_ok : checkTreeNode 11 72 13 [1,3,0,9,10,11,5,7,6,2] [] [] t193023 = true := by
  dsimp only [t193023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212658_ok]
  decide +kernel
def t193022 : CertTree := (.branch false t212655 [(2,t212656),(7,t212657)])
theorem t193022_ok : checkTreeNode 11 72 13 [1,3,0,10,9,7,5,0,6,2] [11] [] t193022 = true := by
  dsimp only [t193022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212655_ok,t212656_ok,t212657_ok]
  decide +kernel
def t193021 : CertTree := (.branch false t212652 [(2,t212653),(7,t212654)])
theorem t193021_ok : checkTreeNode 11 72 13 [1,3,0,11,9,7,5,0,6,2] [10] [] t193021 = true := by
  dsimp only [t193021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212652_ok,t212653_ok,t212654_ok]
  decide +kernel
def t193020 : CertTree := (.branch false t212650 [(7,t212651)])
theorem t193020_ok : checkTreeNode 11 72 13 [1,3,11,9,10,7,5,0,6,2] [] [] t193020 = true := by
  dsimp only [t193020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212650_ok,t212651_ok]
  decide +kernel
def t193019 : CertTree := (.branch false t212647 [(2,t212648),(7,t212649)])
theorem t193019_ok : checkTreeNode 11 72 13 [1,3,0,9,10,7,5,0,6,2] [11] [] t193019 = true := by
  dsimp only [t193019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212647_ok,t212648_ok,t212649_ok]
  decide +kernel
def t193018 : CertTree := (.branch false t212644 [(2,t212645),(7,t212646)])
theorem t193018_ok : checkTreeNode 11 72 13 [1,3,0,9,11,7,5,0,6,2] [10] [] t193018 = true := by
  dsimp only [t193018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212644_ok,t212645_ok,t212646_ok]
  decide +kernel
def t193017 : CertTree := (.conflictDup 3 5 6 8)
theorem t193017_ok : checkTreeNode 11 72 13 [1,3,0,10,7,9,5,12,6,2] [11] [] t193017 = true := by
  decide +kernel
def t193016 : CertTree := (.conflictDup 0 3 4 6)
theorem t193016_ok : checkTreeNode 11 72 13 [1,3,12,10,7,9,5,0,6,2] [11] [] t193016 = true := by
  decide +kernel
def t193015 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193015_ok : checkTreeNode 11 72 13 [1,3,0,10,7,9,5,0,6,2] [12,11] [] t193015 = true := by
  decide +kernel
def t193014 : CertTree := (.conflictDup 3 5 7 9)
theorem t193014_ok : checkTreeNode 11 72 13 [1,3,0,11,7,9,5,12,6,2] [10] [] t193014 = true := by
  decide +kernel
def t193013 : CertTree := (.conflictDup 0 3 4 6)
theorem t193013_ok : checkTreeNode 11 72 13 [1,3,12,11,7,9,5,0,6,2] [10] [] t193013 = true := by
  decide +kernel
def t193012 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193012_ok : checkTreeNode 11 72 13 [1,3,0,11,7,9,5,0,6,2] [12,10] [] t193012 = true := by
  decide +kernel
def t193011 : CertTree := (.conflictDup 4 6 6 8)
theorem t193011_ok : checkTreeNode 11 72 13 [1,3,0,9,7,10,5,12,6,2] [11] [] t193011 = true := by
  decide +kernel
def t193010 : CertTree := (.conflictDup 1 3 5 7)
theorem t193010_ok : checkTreeNode 11 72 13 [1,3,12,9,7,10,5,0,6,2] [11] [] t193010 = true := by
  decide +kernel
def t193009 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193009_ok : checkTreeNode 11 72 13 [1,3,0,9,7,10,5,0,6,2] [12,11] [] t193009 = true := by
  decide +kernel
def t193008 : CertTree := (.conflictDup 0 4 6 9)
theorem t193008_ok : checkTreeNode 11 72 13 [1,3,10,9,7,0,5,12,6,2] [11] [] t193008 = true := by
  decide +kernel
def t193007 : CertTree := (.conflictDup 2 4 4 6)
theorem t193007_ok : checkTreeNode 11 72 13 [1,3,10,9,7,12,5,0,6,2] [11] [] t193007 = true := by
  decide +kernel
def t193006 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t193006_ok : checkTreeNode 11 72 13 [1,3,10,9,7,0,5,0,6,2] [12,11] [] t193006 = true := by
  decide +kernel
def t193005 : CertTree := (.conflictDup 2 4 7 10)
theorem t193005_ok : checkTreeNode 11 72 13 [1,3,11,9,7,0,5,12,6,2] [10] [] t193005 = true := by
  decide +kernel
def t193004 : CertTree := (.conflictDup 0 4 4 7)
theorem t193004_ok : checkTreeNode 11 72 13 [1,3,11,9,7,12,5,0,6,2] [10] [] t193004 = true := by
  decide +kernel
def t193003 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t193003_ok : checkTreeNode 11 72 13 [1,3,11,9,7,0,5,0,6,2] [12,10] [] t193003 = true := by
  decide +kernel
def t193002 : CertTree := (.advance 0 3 t212643)
theorem t193002_ok : checkTreeNode 11 72 13 [1,3,9,11,7,10,5,0,6,2] [] [] t193002 = true := by
  dsimp only [t193002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212643_ok]
  decide +kernel
def t193001 : CertTree := (.conflictDup 3 5 7 9)
theorem t193001_ok : checkTreeNode 11 72 13 [1,3,0,11,7,10,5,12,6,2] [9] [] t193001 = true := by
  decide +kernel
def t193000 : CertTree := (.conflictDup 1 3 5 7)
theorem t193000_ok : checkTreeNode 11 72 13 [1,3,12,11,7,10,5,0,6,2] [9] [] t193000 = true := by
  decide +kernel
def t192999 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192999_ok : checkTreeNode 11 72 13 [1,3,0,11,7,10,5,0,6,2] [12,9] [] t192999 = true := by
  decide +kernel
def t192998 : CertTree := (.conflictDup 4 6 7 9)
theorem t192998_ok : checkTreeNode 11 72 13 [1,3,0,10,7,11,5,12,6,2] [9] [] t192998 = true := by
  decide +kernel
def t192997 : CertTree := (.conflictDup 0 3 5 7)
theorem t192997_ok : checkTreeNode 11 72 13 [1,3,12,10,7,11,5,0,6,2] [9] [] t192997 = true := by
  decide +kernel
def t192996 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192996_ok : checkTreeNode 11 72 13 [1,3,0,10,7,11,5,0,6,2] [12,9] [] t192996 = true := by
  decide +kernel
def t192995 : CertTree := (.conflictDup 0 4 6 10)
theorem t192995_ok : checkTreeNode 11 72 13 [1,3,11,10,7,0,5,12,6,2] [9] [] t192995 = true := by
  decide +kernel
def t192994 : CertTree := (.conflictDup 3 5 5 7)
theorem t192994_ok : checkTreeNode 11 72 13 [1,3,11,10,7,12,5,0,6,2] [9] [] t192994 = true := by
  decide +kernel
def t192993 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t192993_ok : checkTreeNode 11 72 13 [1,3,11,10,7,0,5,0,6,2] [12,9] [] t192993 = true := by
  decide +kernel
def t192992 : CertTree := (.conflictDup 3 5 6 8)
theorem t192992_ok : checkTreeNode 11 72 13 [1,3,0,7,10,9,5,12,6,2] [11] [] t192992 = true := by
  decide +kernel
def t192991 : CertTree := (.conflictDup 2 4 4 6)
theorem t192991_ok : checkTreeNode 11 72 13 [1,3,12,7,10,9,5,0,6,2] [11] [] t192991 = true := by
  decide +kernel
def t192990 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192990_ok : checkTreeNode 11 72 13 [1,3,0,7,10,9,5,0,6,2] [12,11] [] t192990 = true := by
  decide +kernel
def t192989 : CertTree := (.conflictDup 4 6 7 10)
theorem t192989_ok : checkTreeNode 11 72 13 [1,3,0,7,11,9,5,12,6,2] [10] [] t192989 = true := by
  decide +kernel
def t192988 : CertTree := (.branch false t212641 [(7,t212642)])
theorem t192988_ok : checkTreeNode 11 72 13 [1,3,12,7,11,9,5,0,6,2] [10] [] t192988 = true := by
  dsimp only [t192988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212641_ok,t212642_ok]
  decide +kernel
def t192987 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192987_ok : checkTreeNode 11 72 13 [1,3,0,7,11,9,5,0,6,2] [12,10] [] t192987 = true := by
  decide +kernel
def t192986 : CertTree := (.branch false t212639 [(2,t212640)])
theorem t192986_ok : checkTreeNode 11 72 13 [1,3,0,7,9,10,5,12,6,2] [11] [] t192986 = true := by
  dsimp only [t192986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212639_ok,t212640_ok]
  decide +kernel
def t192985 : CertTree := (.conflictDup 1 3 5 7)
theorem t192985_ok : checkTreeNode 11 72 13 [1,3,12,7,9,10,5,0,6,2] [11] [] t192985 = true := by
  decide +kernel
def t192984 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192984_ok : checkTreeNode 11 72 13 [1,3,0,7,9,10,5,0,6,2] [12,11] [] t192984 = true := by
  decide +kernel
def t192983 : CertTree := (.conflictDup 2 4 7 9)
theorem t192983_ok : checkTreeNode 11 72 13 [1,3,11,7,9,0,5,12,6,2] [10] [] t192983 = true := by
  decide +kernel
def t192982 : CertTree := (.conflictDup 1 4 4 6)
theorem t192982_ok : checkTreeNode 11 72 13 [1,3,11,7,9,12,5,0,6,2] [10] [] t192982 = true := by
  decide +kernel
def t192981 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t192981_ok : checkTreeNode 11 72 13 [1,3,11,7,9,0,5,0,6,2] [12,10] [] t192981 = true := by
  decide +kernel
def t192980 : CertTree := (.advance 0 3 t212638)
theorem t192980_ok : checkTreeNode 11 72 13 [1,3,9,7,11,10,5,0,6,2] [] [] t192980 = true := by
  dsimp only [t192980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212638_ok]
  decide +kernel
def t192979 : CertTree := (.conflictDup 3 5 7 9)
theorem t192979_ok : checkTreeNode 11 72 13 [1,3,0,7,11,10,5,12,6,2] [9] [] t192979 = true := by
  decide +kernel
def t192978 : CertTree := (.conflictDup 1 3 5 7)
theorem t192978_ok : checkTreeNode 11 72 13 [1,3,12,7,11,10,5,0,6,2] [9] [] t192978 = true := by
  decide +kernel
def t192977 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192977_ok : checkTreeNode 11 72 13 [1,3,0,7,11,10,5,0,6,2] [12,9] [] t192977 = true := by
  decide +kernel
def t192976 : CertTree := (.conflictDup 3 5 6 8)
theorem t192976_ok : checkTreeNode 11 72 13 [1,3,0,7,10,11,5,12,6,2] [9] [] t192976 = true := by
  decide +kernel
def t192975 : CertTree := (.conflictDup 0 3 5 7)
theorem t192975_ok : checkTreeNode 11 72 13 [1,3,12,7,10,11,5,0,6,2] [9] [] t192975 = true := by
  decide +kernel
def t192974 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192974_ok : checkTreeNode 11 72 13 [1,3,0,7,10,11,5,0,6,2] [12,9] [] t192974 = true := by
  decide +kernel
def t163938 : CertTree := (.conflictDup 3 5 5 8)
theorem t163938_ok : checkTreeNode 11 72 12 [1,3,0,11,10,9,5,7,6,2] [] [] t163938 = true := by
  decide +kernel
def t163937 : CertTree := (.conflictDup 0 3 7 10)
theorem t163937_ok : checkTreeNode 11 72 12 [1,3,11,0,10,9,5,7,6,2] [] [] t163937 = true := by
  decide +kernel
def t163936 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t163936_ok : checkTreeNode 11 72 12 [1,3,0,0,10,9,5,7,6,2] [11] [] t163936 = true := by
  decide +kernel
def t163935 : CertTree := (.conflictDup 4 6 6 10)
theorem t163935_ok : checkTreeNode 11 72 12 [1,3,0,10,11,9,5,7,6,2] [] [] t163935 = true := by
  decide +kernel
def t163934 : CertTree := (.conflictDup 0 3 7 10)
theorem t163934_ok : checkTreeNode 11 72 12 [1,3,11,10,0,9,5,7,6,2] [] [] t163934 = true := by
  decide +kernel
def t163933 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t163933_ok : checkTreeNode 11 72 12 [1,3,0,10,0,9,5,7,6,2] [11] [] t163933 = true := by
  decide +kernel
def t163932 : CertTree := (.conflictDup 4 6 6 10)
theorem t163932_ok : checkTreeNode 11 72 12 [1,3,0,10,9,11,5,7,6,2] [] [] t163932 = true := by
  decide +kernel
def t163931 : CertTree := (.conflictDup 0 3 7 10)
theorem t163931_ok : checkTreeNode 11 72 12 [1,3,11,10,9,0,5,7,6,2] [] [] t163931 = true := by
  decide +kernel
def t163930 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t163930_ok : checkTreeNode 11 72 12 [1,3,0,10,9,0,5,7,6,2] [11] [] t163930 = true := by
  decide +kernel
def t163929 : CertTree := (.advance 6 8 t193023)
theorem t163929_ok : checkTreeNode 11 72 12 [1,3,0,9,10,11,5,7,6,2] [] [] t163929 = true := by
  dsimp only [t163929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193023_ok]
  decide +kernel
def t163928 : CertTree := (.conflictDup 0 3 7 10)
theorem t163928_ok : checkTreeNode 11 72 12 [1,3,11,9,10,0,5,7,6,2] [] [] t163928 = true := by
  decide +kernel
def t163927 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t163927_ok : checkTreeNode 11 72 12 [1,3,0,9,10,0,5,7,6,2] [11] [] t163927 = true := by
  decide +kernel
def t163926 : CertTree := (.conflictDup 3 5 5 8)
theorem t163926_ok : checkTreeNode 11 72 12 [1,3,0,10,11,7,5,9,6,2] [] [] t163926 = true := by
  decide +kernel
def t163925 : CertTree := (.conflictDup 0 3 7 9)
theorem t163925_ok : checkTreeNode 11 72 12 [1,3,11,10,0,7,5,9,6,2] [] [] t163925 = true := by
  decide +kernel
def t163924 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t163924_ok : checkTreeNode 11 72 12 [1,3,0,10,0,7,5,9,6,2] [11] [] t163924 = true := by
  decide +kernel
def t163923 : CertTree := (.conflictDup 3 5 7 10)
theorem t163923_ok : checkTreeNode 11 72 12 [1,3,0,10,9,7,5,11,6,2] [] [] t163923 = true := by
  decide +kernel
def t163922 : CertTree := (.conflictDup 2 4 4 7)
theorem t163922_ok : checkTreeNode 11 72 12 [1,3,11,10,9,7,5,0,6,2] [] [] t163922 = true := by
  decide +kernel
def t163921 : CertTree := (.advance 5 7 t193022)
theorem t163921_ok : checkTreeNode 11 72 12 [1,3,0,10,9,7,5,0,6,2] [11] [] t163921 = true := by
  dsimp only [t163921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193022_ok]
  decide +kernel
def t163920 : CertTree := (.conflictDup 4 6 6 8)
theorem t163920_ok : checkTreeNode 11 72 12 [1,3,10,0,9,7,5,11,6,2] [] [] t163920 = true := by
  decide +kernel
def t163919 : CertTree := (.conflictDup 2 4 4 7)
theorem t163919_ok : checkTreeNode 11 72 12 [1,3,10,11,9,7,5,0,6,2] [] [] t163919 = true := by
  decide +kernel
def t163918 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t163918_ok : checkTreeNode 11 72 12 [1,3,10,0,9,7,5,0,6,2] [11] [] t163918 = true := by
  decide +kernel
def t163917 : CertTree := (.conflictDup 4 6 6 8)
theorem t163917_ok : checkTreeNode 11 72 12 [1,3,0,0,9,7,5,11,6,2] [10] [] t163917 = true := by
  decide +kernel
def t163916 : CertTree := (.advance 5 7 t193021)
theorem t163916_ok : checkTreeNode 11 72 12 [1,3,0,11,9,7,5,0,6,2] [10] [] t163916 = true := by
  dsimp only [t163916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193021_ok]
  decide +kernel
def t163915 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t163915_ok : checkTreeNode 11 72 12 [1,3,11,0,9,7,5,0,6,2] [10] [] t163915 = true := by
  decide +kernel
def t163914 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t163914_ok : checkTreeNode 11 72 12 [1,3,0,0,9,7,5,0,6,2] [11,10] [] t163914 = true := by
  decide +kernel
def t163913 : CertTree := (.conflictDup 4 6 7 10)
theorem t163913_ok : checkTreeNode 11 72 12 [1,3,0,9,11,7,5,10,6,2] [] [] t163913 = true := by
  decide +kernel
def t163912 : CertTree := (.conflictDup 1 4 6 10)
theorem t163912_ok : checkTreeNode 11 72 12 [1,3,11,9,0,7,5,10,6,2] [] [] t163912 = true := by
  decide +kernel
def t163911 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t163911_ok : checkTreeNode 11 72 12 [1,3,0,9,0,7,5,10,6,2] [11] [] t163911 = true := by
  decide +kernel
def t163910 : CertTree := (.conflictDup 3 5 7 10)
theorem t163910_ok : checkTreeNode 11 72 12 [1,3,0,9,10,7,5,11,6,2] [] [] t163910 = true := by
  decide +kernel
def t163909 : CertTree := (.advance 5 7 t193020)
theorem t163909_ok : checkTreeNode 11 72 12 [1,3,11,9,10,7,5,0,6,2] [] [] t163909 = true := by
  dsimp only [t163909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193020_ok]
  decide +kernel
def t163908 : CertTree := (.advance 5 7 t193019)
theorem t163908_ok : checkTreeNode 11 72 12 [1,3,0,9,10,7,5,0,6,2] [11] [] t163908 = true := by
  dsimp only [t163908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193019_ok]
  decide +kernel
def t163907 : CertTree := (.conflictDup 2 4 7 10)
theorem t163907_ok : checkTreeNode 11 72 12 [1,3,10,9,0,7,5,11,6,2] [] [] t163907 = true := by
  decide +kernel
def t163906 : CertTree := (.conflictDup 0 4 4 7)
theorem t163906_ok : checkTreeNode 11 72 12 [1,3,10,9,11,7,5,0,6,2] [] [] t163906 = true := by
  decide +kernel
def t163905 : CertTree := (.dual 8 [(1,p 0x2a520e25061e2948),(4,p 0x294a)] [])
theorem t163905_ok : checkTreeNode 11 72 12 [1,3,10,9,0,7,5,0,6,2] [11] [] t163905 = true := by
  decide +kernel
def t163904 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t163904_ok : checkTreeNode 11 72 12 [1,3,0,9,0,7,5,11,6,2] [10] [] t163904 = true := by
  decide +kernel
def t163903 : CertTree := (.advance 5 7 t193018)
theorem t163903_ok : checkTreeNode 11 72 12 [1,3,0,9,11,7,5,0,6,2] [10] [] t163903 = true := by
  dsimp only [t163903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193018_ok]
  decide +kernel
def t163902 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t163902_ok : checkTreeNode 11 72 12 [1,3,11,9,0,7,5,0,6,2] [10] [] t163902 = true := by
  decide +kernel
def t163901 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163901_ok : checkTreeNode 11 72 12 [1,3,0,9,0,7,5,0,6,2] [11,10] [] t163901 = true := by
  decide +kernel
def t163900 : CertTree := (.conflictDup 3 5 7 9)
theorem t163900_ok : checkTreeNode 11 72 12 [1,3,0,10,7,9,5,11,6,2] [] [] t163900 = true := by
  decide +kernel
def t163899 : CertTree := (.conflictDup 1 3 5 7)
theorem t163899_ok : checkTreeNode 11 72 12 [1,3,11,10,7,9,5,0,6,2] [] [] t163899 = true := by
  decide +kernel
def t163898 : CertTree := (.branch false t193015 [(2,t193016),(7,t193017)])
theorem t163898_ok : checkTreeNode 11 72 12 [1,3,0,10,7,9,5,0,6,2] [11] [] t163898 = true := by
  dsimp only [t163898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193015_ok,t193016_ok,t193017_ok]
  decide +kernel
def t163897 : CertTree := (.conflictDup 4 6 6 8)
theorem t163897_ok : checkTreeNode 11 72 12 [1,3,0,0,7,9,5,11,6,2] [10] [] t163897 = true := by
  decide +kernel
def t163896 : CertTree := (.branch false t193012 [(2,t193013),(7,t193014)])
theorem t163896_ok : checkTreeNode 11 72 12 [1,3,0,11,7,9,5,0,6,2] [10] [] t163896 = true := by
  dsimp only [t163896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193012_ok,t193013_ok,t193014_ok]
  decide +kernel
def t163895 : CertTree := (.conflictDup 1 3 5 7)
theorem t163895_ok : checkTreeNode 11 72 12 [1,3,11,0,7,9,5,0,6,2] [10] [] t163895 = true := by
  decide +kernel
def t163894 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t163894_ok : checkTreeNode 11 72 12 [1,3,0,0,7,9,5,0,6,2] [11,10] [] t163894 = true := by
  decide +kernel
def t163893 : CertTree := (.conflictDup 4 6 7 9)
theorem t163893_ok : checkTreeNode 11 72 12 [1,3,0,9,7,10,5,11,6,2] [] [] t163893 = true := by
  decide +kernel
def t163892 : CertTree := (.conflictDup 0 3 5 7)
theorem t163892_ok : checkTreeNode 11 72 12 [1,3,11,9,7,10,5,0,6,2] [] [] t163892 = true := by
  decide +kernel
def t163891 : CertTree := (.branch false t193009 [(2,t193010),(7,t193011)])
theorem t163891_ok : checkTreeNode 11 72 12 [1,3,0,9,7,10,5,0,6,2] [11] [] t163891 = true := by
  dsimp only [t163891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193009_ok,t193010_ok,t193011_ok]
  decide +kernel
def t163890 : CertTree := (.conflictDup 2 4 7 10)
theorem t163890_ok : checkTreeNode 11 72 12 [1,3,10,9,7,0,5,11,6,2] [] [] t163890 = true := by
  decide +kernel
def t163889 : CertTree := (.conflictDup 3 5 5 7)
theorem t163889_ok : checkTreeNode 11 72 12 [1,3,10,9,7,11,5,0,6,2] [] [] t163889 = true := by
  decide +kernel
def t163888 : CertTree := (.branch false t193006 [(5,t193007),(7,t193008)])
theorem t163888_ok : checkTreeNode 11 72 12 [1,3,10,9,7,0,5,0,6,2] [11] [] t163888 = true := by
  dsimp only [t163888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193006_ok,t193007_ok,t193008_ok]
  decide +kernel
def t163887 : CertTree := (.conflictDup 3 5 6 8)
theorem t163887_ok : checkTreeNode 11 72 12 [1,3,0,9,7,0,5,11,6,2] [10] [] t163887 = true := by
  decide +kernel
def t163886 : CertTree := (.conflictDup 3 5 5 7)
theorem t163886_ok : checkTreeNode 11 72 12 [1,3,0,9,7,11,5,0,6,2] [10] [] t163886 = true := by
  decide +kernel
def t163885 : CertTree := (.branch false t193003 [(5,t193004),(7,t193005)])
theorem t163885_ok : checkTreeNode 11 72 12 [1,3,11,9,7,0,5,0,6,2] [10] [] t163885 = true := by
  dsimp only [t163885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193003_ok,t193004_ok,t193005_ok]
  decide +kernel
def t163884 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163884_ok : checkTreeNode 11 72 12 [1,3,0,9,7,0,5,0,6,2] [11,10] [] t163884 = true := by
  decide +kernel
def t163883 : CertTree := (.conflictDup 4 6 7 10)
theorem t163883_ok : checkTreeNode 11 72 12 [1,3,9,0,7,11,5,10,6,2] [] [] t163883 = true := by
  decide +kernel
def t163882 : CertTree := (.conflictDup 3 5 7 10)
theorem t163882_ok : checkTreeNode 11 72 12 [1,3,9,11,7,0,5,10,6,2] [] [] t163882 = true := by
  decide +kernel
def t163881 : CertTree := (.dual 5000 [(769,p 0x44731458a41842082102),(385,p 0x3c63142108)] [])
theorem t163881_ok : checkTreeNode 11 72 12 [1,3,9,0,7,0,5,10,6,2] [11] [] t163881 = true := by
  decide +kernel
def t163880 : CertTree := (.conflictDup 4 6 7 9)
theorem t163880_ok : checkTreeNode 11 72 12 [1,3,9,0,7,10,5,11,6,2] [] [] t163880 = true := by
  decide +kernel
def t163879 : CertTree := (.advance 1 3 t193002)
theorem t163879_ok : checkTreeNode 11 72 12 [1,3,9,11,7,10,5,0,6,2] [] [] t163879 = true := by
  dsimp only [t163879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193002_ok]
  decide +kernel
def t163878 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t163878_ok : checkTreeNode 11 72 12 [1,3,9,0,7,10,5,0,6,2] [11] [] t163878 = true := by
  decide +kernel
def t163877 : CertTree := (.conflictDup 2 4 7 10)
theorem t163877_ok : checkTreeNode 11 72 12 [1,3,9,10,7,0,5,11,6,2] [] [] t163877 = true := by
  decide +kernel
def t163876 : CertTree := (.conflictDup 0 4 4 7)
theorem t163876_ok : checkTreeNode 11 72 12 [1,3,9,10,7,11,5,0,6,2] [] [] t163876 = true := by
  decide +kernel
def t163875 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t163875_ok : checkTreeNode 11 72 12 [1,3,9,10,7,0,5,0,6,2] [11] [] t163875 = true := by
  decide +kernel
def t163874 : CertTree := (.conflictDup 4 6 7 9)
theorem t163874_ok : checkTreeNode 11 72 12 [1,3,0,0,7,10,5,11,6,2] [9] [] t163874 = true := by
  decide +kernel
def t163873 : CertTree := (.branch false t192999 [(2,t193000),(7,t193001)])
theorem t163873_ok : checkTreeNode 11 72 12 [1,3,0,11,7,10,5,0,6,2] [9] [] t163873 = true := by
  dsimp only [t163873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192999_ok,t193000_ok,t193001_ok]
  decide +kernel
def t163872 : CertTree := (.conflictDup 0 3 5 7)
theorem t163872_ok : checkTreeNode 11 72 12 [1,3,11,0,7,10,5,0,6,2] [9] [] t163872 = true := by
  decide +kernel
def t163871 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t163871_ok : checkTreeNode 11 72 12 [1,3,0,0,7,10,5,0,6,2] [11,9] [] t163871 = true := by
  decide +kernel
def t163870 : CertTree := (.conflictDup 3 5 7 9)
theorem t163870_ok : checkTreeNode 11 72 12 [1,3,0,10,7,0,5,11,6,2] [9] [] t163870 = true := by
  decide +kernel
def t163869 : CertTree := (.branch false t192996 [(2,t192997),(7,t192998)])
theorem t163869_ok : checkTreeNode 11 72 12 [1,3,0,10,7,11,5,0,6,2] [9] [] t163869 = true := by
  dsimp only [t163869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192996_ok,t192997_ok,t192998_ok]
  decide +kernel
def t163868 : CertTree := (.branch false t192993 [(5,t192994),(7,t192995)])
theorem t163868_ok : checkTreeNode 11 72 12 [1,3,11,10,7,0,5,0,6,2] [9] [] t163868 = true := by
  dsimp only [t163868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192993_ok,t192994_ok,t192995_ok]
  decide +kernel
def t163867 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163867_ok : checkTreeNode 11 72 12 [1,3,0,10,7,0,5,0,6,2] [11,9] [] t163867 = true := by
  decide +kernel
def t163866 : CertTree := (.conflictDup 3 5 7 10)
theorem t163866_ok : checkTreeNode 11 72 12 [1,3,0,7,11,9,5,10,6,2] [] [] t163866 = true := by
  decide +kernel
def t163865 : CertTree := (.conflictDup 2 4 7 10)
theorem t163865_ok : checkTreeNode 11 72 12 [1,3,11,7,0,9,5,10,6,2] [] [] t163865 = true := by
  decide +kernel
def t163864 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t163864_ok : checkTreeNode 11 72 12 [1,3,0,7,0,9,5,10,6,2] [11] [] t163864 = true := by
  decide +kernel
def t163863 : CertTree := (.conflictDup 4 6 7 10)
theorem t163863_ok : checkTreeNode 11 72 12 [1,3,0,7,10,9,5,11,6,2] [] [] t163863 = true := by
  decide +kernel
def t163862 : CertTree := (.conflictDup 1 3 5 7)
theorem t163862_ok : checkTreeNode 11 72 12 [1,3,11,7,10,9,5,0,6,2] [] [] t163862 = true := by
  decide +kernel
def t163861 : CertTree := (.branch false t192990 [(2,t192991),(7,t192992)])
theorem t163861_ok : checkTreeNode 11 72 12 [1,3,0,7,10,9,5,0,6,2] [11] [] t163861 = true := by
  dsimp only [t163861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192990_ok,t192991_ok,t192992_ok]
  decide +kernel
def t163860 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t163860_ok : checkTreeNode 11 72 12 [1,3,0,7,0,9,5,11,6,2] [10] [] t163860 = true := by
  decide +kernel
def t163859 : CertTree := (.branch false t192987 [(2,t192988),(7,t192989)])
theorem t163859_ok : checkTreeNode 11 72 12 [1,3,0,7,11,9,5,0,6,2] [10] [] t163859 = true := by
  dsimp only [t163859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192987_ok,t192988_ok,t192989_ok]
  decide +kernel
def t163858 : CertTree := (.conflictDup 1 3 5 7)
theorem t163858_ok : checkTreeNode 11 72 12 [1,3,11,7,0,9,5,0,6,2] [10] [] t163858 = true := by
  decide +kernel
def t163857 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163857_ok : checkTreeNode 11 72 12 [1,3,0,7,0,9,5,0,6,2] [11,10] [] t163857 = true := by
  decide +kernel
def t163856 : CertTree := (.conflictDup 4 6 7 10)
theorem t163856_ok : checkTreeNode 11 72 12 [1,3,0,7,9,10,5,11,6,2] [] [] t163856 = true := by
  decide +kernel
def t163855 : CertTree := (.conflictDup 0 3 5 7)
theorem t163855_ok : checkTreeNode 11 72 12 [1,3,11,7,9,10,5,0,6,2] [] [] t163855 = true := by
  decide +kernel
def t163854 : CertTree := (.branch false t192984 [(2,t192985),(7,t192986)])
theorem t163854_ok : checkTreeNode 11 72 12 [1,3,0,7,9,10,5,0,6,2] [11] [] t163854 = true := by
  dsimp only [t163854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192984_ok,t192985_ok,t192986_ok]
  decide +kernel
def t163853 : CertTree := (.conflictDup 2 4 7 9)
theorem t163853_ok : checkTreeNode 11 72 12 [1,3,10,7,9,0,5,11,6,2] [] [] t163853 = true := by
  decide +kernel
def t163852 : CertTree := (.conflictDup 3 5 5 7)
theorem t163852_ok : checkTreeNode 11 72 12 [1,3,10,7,9,11,5,0,6,2] [] [] t163852 = true := by
  decide +kernel
def t163851 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t163851_ok : checkTreeNode 11 72 12 [1,3,10,7,9,0,5,0,6,2] [11] [] t163851 = true := by
  decide +kernel
def t163850 : CertTree := (.conflictDup 3 5 6 8)
theorem t163850_ok : checkTreeNode 11 72 12 [1,3,0,7,9,0,5,11,6,2] [10] [] t163850 = true := by
  decide +kernel
def t163849 : CertTree := (.conflictDup 3 5 5 7)
theorem t163849_ok : checkTreeNode 11 72 12 [1,3,0,7,9,11,5,0,6,2] [10] [] t163849 = true := by
  decide +kernel
def t163848 : CertTree := (.branch false t192981 [(5,t192982),(7,t192983)])
theorem t163848_ok : checkTreeNode 11 72 12 [1,3,11,7,9,0,5,0,6,2] [10] [] t163848 = true := by
  dsimp only [t163848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192981_ok,t192982_ok,t192983_ok]
  decide +kernel
def t163847 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163847_ok : checkTreeNode 11 72 12 [1,3,0,7,9,0,5,0,6,2] [11,10] [] t163847 = true := by
  decide +kernel
def t163846 : CertTree := (.conflictDup 1 4 7 10)
theorem t163846_ok : checkTreeNode 11 72 12 [1,3,9,7,0,10,5,11,6,2] [] [] t163846 = true := by
  decide +kernel
def t163845 : CertTree := (.advance 1 3 t192980)
theorem t163845_ok : checkTreeNode 11 72 12 [1,3,9,7,11,10,5,0,6,2] [] [] t163845 = true := by
  dsimp only [t163845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192980_ok]
  decide +kernel
def t163844 : CertTree := (.dual 5 [(1,p 0x152507162948),(3,p 0x294a)] [])
theorem t163844_ok : checkTreeNode 11 72 12 [1,3,9,7,0,10,5,0,6,2] [11] [] t163844 = true := by
  decide +kernel
def t163843 : CertTree := (.conflictDup 1 4 7 10)
theorem t163843_ok : checkTreeNode 11 72 12 [1,3,9,7,10,0,5,11,6,2] [] [] t163843 = true := by
  decide +kernel
def t163842 : CertTree := (.conflictDup 2 4 5 7)
theorem t163842_ok : checkTreeNode 11 72 12 [1,3,9,7,10,11,5,0,6,2] [] [] t163842 = true := by
  decide +kernel
def t163841 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t163841_ok : checkTreeNode 11 72 12 [1,3,9,7,10,0,5,0,6,2] [11] [] t163841 = true := by
  decide +kernel
def t163840 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t163840_ok : checkTreeNode 11 72 12 [1,3,0,7,0,10,5,11,6,2] [9] [] t163840 = true := by
  decide +kernel
def t163839 : CertTree := (.branch false t192977 [(2,t192978),(7,t192979)])
theorem t163839_ok : checkTreeNode 11 72 12 [1,3,0,7,11,10,5,0,6,2] [9] [] t163839 = true := by
  dsimp only [t163839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192977_ok,t192978_ok,t192979_ok]
  decide +kernel
def t163838 : CertTree := (.conflictDup 0 3 5 7)
theorem t163838_ok : checkTreeNode 11 72 12 [1,3,11,7,0,10,5,0,6,2] [9] [] t163838 = true := by
  decide +kernel
def t163837 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163837_ok : checkTreeNode 11 72 12 [1,3,0,7,0,10,5,0,6,2] [11,9] [] t163837 = true := by
  decide +kernel
def t163836 : CertTree := (.conflictDup 3 5 7 9)
theorem t163836_ok : checkTreeNode 11 72 12 [1,3,0,7,10,0,5,11,6,2] [9] [] t163836 = true := by
  decide +kernel
def t163835 : CertTree := (.branch false t192974 [(2,t192975),(7,t192976)])
theorem t163835_ok : checkTreeNode 11 72 12 [1,3,0,7,10,11,5,0,6,2] [9] [] t163835 = true := by
  dsimp only [t163835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192974_ok,t192975_ok,t192976_ok]
  decide +kernel
def t163834 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t163834_ok : checkTreeNode 11 72 12 [1,3,11,7,10,0,5,0,6,2] [9] [] t163834 = true := by
  decide +kernel
def t163833 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163833_ok : checkTreeNode 11 72 12 [1,3,0,7,10,0,5,0,6,2] [11,9] [] t163833 = true := by
  decide +kernel
def t127407 : CertTree := (.branch false t163936 [(2,t163937),(3,t163938)])
theorem t127407_ok : checkTreeNode 11 72 11 [1,3,0,0,10,9,5,7,6,2] [] [] t127407 = true := by
  dsimp only [t127407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163936_ok,t163937_ok,t163938_ok]
  decide +kernel
def t127406 : CertTree := (.branch false t163933 [(2,t163934),(4,t163935)])
theorem t127406_ok : checkTreeNode 11 72 11 [1,3,0,10,0,9,5,7,6,2] [] [] t127406 = true := by
  dsimp only [t127406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163933_ok,t163934_ok,t163935_ok]
  decide +kernel
def t127405 : CertTree := (.conflictDup 1 3 7 9)
theorem t127405_ok : checkTreeNode 11 72 11 [1,3,10,0,0,9,5,7,6,2] [] [] t127405 = true := by
  decide +kernel
def t127404 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t127404_ok : checkTreeNode 11 72 11 [1,3,0,0,0,9,5,7,6,2] [10] [] t127404 = true := by
  decide +kernel
def t127403 : CertTree := (.conflictDup 5 7 7 10)
theorem t127403_ok : checkTreeNode 11 72 11 [1,3,0,0,9,10,5,7,6,2] [] [] t127403 = true := by
  decide +kernel
def t127402 : CertTree := (.branch false t163930 [(2,t163931),(5,t163932)])
theorem t127402_ok : checkTreeNode 11 72 11 [1,3,0,10,9,0,5,7,6,2] [] [] t127402 = true := by
  dsimp only [t127402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163930_ok,t163931_ok,t163932_ok]
  decide +kernel
def t127401 : CertTree := (.conflictDup 1 3 7 9)
theorem t127401_ok : checkTreeNode 11 72 11 [1,3,10,0,9,0,5,7,6,2] [] [] t127401 = true := by
  decide +kernel
def t127400 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t127400_ok : checkTreeNode 11 72 11 [1,3,0,0,9,0,5,7,6,2] [10] [] t127400 = true := by
  decide +kernel
def t127399 : CertTree := (.conflictDup 5 7 7 10)
theorem t127399_ok : checkTreeNode 11 72 11 [1,3,0,9,0,10,5,7,6,2] [] [] t127399 = true := by
  decide +kernel
def t127398 : CertTree := (.branch false t163927 [(2,t163928),(5,t163929)])
theorem t127398_ok : checkTreeNode 11 72 11 [1,3,0,9,10,0,5,7,6,2] [] [] t127398 = true := by
  dsimp only [t127398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163927_ok,t163928_ok,t163929_ok]
  decide +kernel
def t127397 : CertTree := (.conflictDup 1 3 7 9)
theorem t127397_ok : checkTreeNode 11 72 11 [1,3,10,9,0,0,5,7,6,2] [] [] t127397 = true := by
  decide +kernel
def t127396 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t127396_ok : checkTreeNode 11 72 11 [1,3,0,9,0,0,5,7,6,2] [10] [] t127396 = true := by
  decide +kernel
def t127395 : CertTree := (.conflictDup 4 6 7 10)
theorem t127395_ok : checkTreeNode 11 72 11 [1,3,0,0,10,7,5,9,6,2] [] [] t127395 = true := by
  decide +kernel
def t127394 : CertTree := (.branch false t163924 [(2,t163925),(4,t163926)])
theorem t127394_ok : checkTreeNode 11 72 11 [1,3,0,10,0,7,5,9,6,2] [] [] t127394 = true := by
  dsimp only [t127394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163924_ok,t163925_ok,t163926_ok]
  decide +kernel
def t127393 : CertTree := (.conflictDup 0 3 6 8)
theorem t127393_ok : checkTreeNode 11 72 11 [1,3,10,0,0,7,5,9,6,2] [] [] t127393 = true := by
  decide +kernel
def t127392 : CertTree := (.dual 4 [(1,p 0x3cb24318818c2)] [])
theorem t127392_ok : checkTreeNode 11 72 11 [1,3,0,0,0,7,5,9,6,2] [10] [] t127392 = true := by
  decide +kernel
def t127391 : CertTree := (.conflictDup 4 6 7 9)
theorem t127391_ok : checkTreeNode 11 72 11 [1,3,0,0,9,7,5,10,6,2] [] [] t127391 = true := by
  decide +kernel
def t127390 : CertTree := (.branch false t163921 [(2,t163922),(7,t163923)])
theorem t127390_ok : checkTreeNode 11 72 11 [1,3,0,10,9,7,5,0,6,2] [] [] t127390 = true := by
  dsimp only [t127390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163921_ok,t163922_ok,t163923_ok]
  decide +kernel
def t127389 : CertTree := (.branch false t163918 [(3,t163919),(7,t163920)])
theorem t127389_ok : checkTreeNode 11 72 11 [1,3,10,0,9,7,5,0,6,2] [] [] t127389 = true := by
  dsimp only [t127389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163918_ok,t163919_ok,t163920_ok]
  decide +kernel
def t127388 : CertTree := (.branch false t163914 [(2,t163915),(3,t163916),(7,t163917)])
theorem t127388_ok : checkTreeNode 11 72 11 [1,3,0,0,9,7,5,0,6,2] [10] [] t127388 = true := by
  dsimp only [t127388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163914_ok,t163915_ok,t163916_ok,t163917_ok]
  decide +kernel
def t127387 : CertTree := (.branch false t163911 [(2,t163912),(4,t163913)])
theorem t127387_ok : checkTreeNode 11 72 11 [1,3,0,9,0,7,5,10,6,2] [] [] t127387 = true := by
  dsimp only [t127387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163911_ok,t163912_ok,t163913_ok]
  decide +kernel
def t127386 : CertTree := (.branch false t163908 [(2,t163909),(7,t163910)])
theorem t127386_ok : checkTreeNode 11 72 11 [1,3,0,9,10,7,5,0,6,2] [] [] t127386 = true := by
  dsimp only [t127386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163908_ok,t163909_ok,t163910_ok]
  decide +kernel
def t127385 : CertTree := (.branch false t163905 [(4,t163906),(7,t163907)])
theorem t127385_ok : checkTreeNode 11 72 11 [1,3,10,9,0,7,5,0,6,2] [] [] t127385 = true := by
  dsimp only [t127385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163905_ok,t163906_ok,t163907_ok]
  decide +kernel
def t127384 : CertTree := (.branch false t163901 [(2,t163902),(4,t163903),(7,t163904)])
theorem t127384_ok : checkTreeNode 11 72 11 [1,3,0,9,0,7,5,0,6,2] [10] [] t127384 = true := by
  dsimp only [t127384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163901_ok,t163902_ok,t163903_ok,t163904_ok]
  decide +kernel
def t127383 : CertTree := (.conflictDup 4 6 7 10)
theorem t127383_ok : checkTreeNode 11 72 11 [1,3,0,0,7,10,5,9,6,2] [] [] t127383 = true := by
  decide +kernel
def t127382 : CertTree := (.conflictDup 3 5 7 10)
theorem t127382_ok : checkTreeNode 11 72 11 [1,3,0,10,7,0,5,9,6,2] [] [] t127382 = true := by
  decide +kernel
def t127381 : CertTree := (.conflictDup 0 3 6 8)
theorem t127381_ok : checkTreeNode 11 72 11 [1,3,10,0,7,0,5,9,6,2] [] [] t127381 = true := by
  decide +kernel
def t127380 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t127380_ok : checkTreeNode 11 72 11 [1,3,0,0,7,0,5,9,6,2] [10] [] t127380 = true := by
  decide +kernel
def t127379 : CertTree := (.conflictDup 4 6 7 9)
theorem t127379_ok : checkTreeNode 11 72 11 [1,3,0,0,7,9,5,10,6,2] [] [] t127379 = true := by
  decide +kernel
def t127378 : CertTree := (.branch false t163898 [(2,t163899),(7,t163900)])
theorem t127378_ok : checkTreeNode 11 72 11 [1,3,0,10,7,9,5,0,6,2] [] [] t127378 = true := by
  dsimp only [t127378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163898_ok,t163899_ok,t163900_ok]
  decide +kernel
def t127377 : CertTree := (.conflictDup 0 3 5 7)
theorem t127377_ok : checkTreeNode 11 72 11 [1,3,10,0,7,9,5,0,6,2] [] [] t127377 = true := by
  decide +kernel
def t127376 : CertTree := (.branch false t163894 [(2,t163895),(3,t163896),(7,t163897)])
theorem t127376_ok : checkTreeNode 11 72 11 [1,3,0,0,7,9,5,0,6,2] [10] [] t127376 = true := by
  dsimp only [t127376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163894_ok,t163895_ok,t163896_ok,t163897_ok]
  decide +kernel
def t127375 : CertTree := (.conflictDup 3 5 7 9)
theorem t127375_ok : checkTreeNode 11 72 11 [1,3,0,9,7,0,5,10,6,2] [] [] t127375 = true := by
  decide +kernel
def t127374 : CertTree := (.branch false t163891 [(2,t163892),(7,t163893)])
theorem t127374_ok : checkTreeNode 11 72 11 [1,3,0,9,7,10,5,0,6,2] [] [] t127374 = true := by
  dsimp only [t127374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163891_ok,t163892_ok,t163893_ok]
  decide +kernel
def t127373 : CertTree := (.branch false t163888 [(5,t163889),(7,t163890)])
theorem t127373_ok : checkTreeNode 11 72 11 [1,3,10,9,7,0,5,0,6,2] [] [] t127373 = true := by
  dsimp only [t127373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163888_ok,t163889_ok,t163890_ok]
  decide +kernel
def t127372 : CertTree := (.branch false t163884 [(2,t163885),(5,t163886),(7,t163887)])
theorem t127372_ok : checkTreeNode 11 72 11 [1,3,0,9,7,0,5,0,6,2] [10] [] t127372 = true := by
  dsimp only [t127372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163884_ok,t163885_ok,t163886_ok,t163887_ok]
  decide +kernel
def t127371 : CertTree := (.branch false t163881 [(3,t163882),(5,t163883)])
theorem t127371_ok : checkTreeNode 11 72 11 [1,3,9,0,7,0,5,10,6,2] [] [] t127371 = true := by
  dsimp only [t127371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163881_ok,t163882_ok,t163883_ok]
  decide +kernel
def t127370 : CertTree := (.branch false t163878 [(3,t163879),(7,t163880)])
theorem t127370_ok : checkTreeNode 11 72 11 [1,3,9,0,7,10,5,0,6,2] [] [] t127370 = true := by
  dsimp only [t127370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163878_ok,t163879_ok,t163880_ok]
  decide +kernel
def t127369 : CertTree := (.branch false t163875 [(5,t163876),(7,t163877)])
theorem t127369_ok : checkTreeNode 11 72 11 [1,3,9,10,7,0,5,0,6,2] [] [] t127369 = true := by
  dsimp only [t127369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163875_ok,t163876_ok,t163877_ok]
  decide +kernel
def t127368 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t127368_ok : checkTreeNode 11 72 11 [1,3,9,0,7,0,5,0,6,2] [10] [] t127368 = true := by
  decide +kernel
def t127367 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t127367_ok : checkTreeNode 11 72 11 [1,3,0,0,7,0,5,10,6,2] [9] [] t127367 = true := by
  decide +kernel
def t127366 : CertTree := (.branch false t163871 [(2,t163872),(3,t163873),(7,t163874)])
theorem t127366_ok : checkTreeNode 11 72 11 [1,3,0,0,7,10,5,0,6,2] [9] [] t127366 = true := by
  dsimp only [t127366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163871_ok,t163872_ok,t163873_ok,t163874_ok]
  decide +kernel
def t127365 : CertTree := (.branch false t163867 [(2,t163868),(5,t163869),(7,t163870)])
theorem t127365_ok : checkTreeNode 11 72 11 [1,3,0,10,7,0,5,0,6,2] [9] [] t127365 = true := by
  dsimp only [t127365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163867_ok,t163868_ok,t163869_ok,t163870_ok]
  decide +kernel
def t127364 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t127364_ok : checkTreeNode 11 72 11 [1,3,10,0,7,0,5,0,6,2] [9] [] t127364 = true := by
  decide +kernel
def t127363 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t127363_ok : checkTreeNode 11 72 11 [1,3,0,0,7,0,5,0,6,2] [10,9] [] t127363 = true := by
  decide +kernel
def t127362 : CertTree := (.conflictDup 5 7 7 9)
theorem t127362_ok : checkTreeNode 11 72 11 [1,3,0,7,0,10,5,9,6,2] [] [] t127362 = true := by
  decide +kernel
def t127361 : CertTree := (.conflictDup 3 5 7 10)
theorem t127361_ok : checkTreeNode 11 72 11 [1,3,0,7,10,0,5,9,6,2] [] [] t127361 = true := by
  decide +kernel
def t127360 : CertTree := (.conflictDup 2 4 7 10)
theorem t127360_ok : checkTreeNode 11 72 11 [1,3,10,7,0,0,5,9,6,2] [] [] t127360 = true := by
  decide +kernel
def t127359 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t127359_ok : checkTreeNode 11 72 11 [1,3,0,7,0,0,5,9,6,2] [10] [] t127359 = true := by
  decide +kernel
def t127358 : CertTree := (.branch false t163864 [(2,t163865),(4,t163866)])
theorem t127358_ok : checkTreeNode 11 72 11 [1,3,0,7,0,9,5,10,6,2] [] [] t127358 = true := by
  dsimp only [t127358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163864_ok,t163865_ok,t163866_ok]
  decide +kernel
def t127357 : CertTree := (.branch false t163861 [(2,t163862),(7,t163863)])
theorem t127357_ok : checkTreeNode 11 72 11 [1,3,0,7,10,9,5,0,6,2] [] [] t127357 = true := by
  dsimp only [t127357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163861_ok,t163862_ok,t163863_ok]
  decide +kernel
def t127356 : CertTree := (.conflictDup 0 3 5 7)
theorem t127356_ok : checkTreeNode 11 72 11 [1,3,10,7,0,9,5,0,6,2] [] [] t127356 = true := by
  decide +kernel
def t127355 : CertTree := (.branch false t163857 [(2,t163858),(4,t163859),(7,t163860)])
theorem t127355_ok : checkTreeNode 11 72 11 [1,3,0,7,0,9,5,0,6,2] [10] [] t127355 = true := by
  dsimp only [t127355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163857_ok,t163858_ok,t163859_ok,t163860_ok]
  decide +kernel
def t127354 : CertTree := (.conflictDup 3 5 7 9)
theorem t127354_ok : checkTreeNode 11 72 11 [1,3,0,7,9,0,5,10,6,2] [] [] t127354 = true := by
  decide +kernel
def t127353 : CertTree := (.branch false t163854 [(2,t163855),(7,t163856)])
theorem t127353_ok : checkTreeNode 11 72 11 [1,3,0,7,9,10,5,0,6,2] [] [] t127353 = true := by
  dsimp only [t127353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163854_ok,t163855_ok,t163856_ok]
  decide +kernel
def t127352 : CertTree := (.branch false t163851 [(5,t163852),(7,t163853)])
theorem t127352_ok : checkTreeNode 11 72 11 [1,3,10,7,9,0,5,0,6,2] [] [] t127352 = true := by
  dsimp only [t127352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163851_ok,t163852_ok,t163853_ok]
  decide +kernel
def t127351 : CertTree := (.branch false t163847 [(2,t163848),(5,t163849),(7,t163850)])
theorem t127351_ok : checkTreeNode 11 72 11 [1,3,0,7,9,0,5,0,6,2] [10] [] t127351 = true := by
  dsimp only [t127351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163847_ok,t163848_ok,t163849_ok,t163850_ok]
  decide +kernel
def t127350 : CertTree := (.conflictDup 2 4 7 9)
theorem t127350_ok : checkTreeNode 11 72 11 [1,3,9,7,0,0,5,10,6,2] [] [] t127350 = true := by
  decide +kernel
def t127349 : CertTree := (.branch false t163844 [(4,t163845),(7,t163846)])
theorem t127349_ok : checkTreeNode 11 72 11 [1,3,9,7,0,10,5,0,6,2] [] [] t127349 = true := by
  dsimp only [t127349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163844_ok,t163845_ok,t163846_ok]
  decide +kernel
def t127348 : CertTree := (.branch false t163841 [(5,t163842),(7,t163843)])
theorem t127348_ok : checkTreeNode 11 72 11 [1,3,9,7,10,0,5,0,6,2] [] [] t127348 = true := by
  dsimp only [t127348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163841_ok,t163842_ok,t163843_ok]
  decide +kernel
def t127347 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t127347_ok : checkTreeNode 11 72 11 [1,3,9,7,0,0,5,0,6,2] [10] [] t127347 = true := by
  decide +kernel
def t127346 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t127346_ok : checkTreeNode 11 72 11 [1,3,0,7,0,0,5,10,6,2] [9] [] t127346 = true := by
  decide +kernel
def t127345 : CertTree := (.branch false t163837 [(2,t163838),(4,t163839),(7,t163840)])
theorem t127345_ok : checkTreeNode 11 72 11 [1,3,0,7,0,10,5,0,6,2] [9] [] t127345 = true := by
  dsimp only [t127345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163837_ok,t163838_ok,t163839_ok,t163840_ok]
  decide +kernel
def t127344 : CertTree := (.branch false t163833 [(2,t163834),(5,t163835),(7,t163836)])
theorem t127344_ok : checkTreeNode 11 72 11 [1,3,0,7,10,0,5,0,6,2] [9] [] t127344 = true := by
  dsimp only [t127344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163833_ok,t163834_ok,t163835_ok,t163836_ok]
  decide +kernel
def t127343 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t127343_ok : checkTreeNode 11 72 11 [1,3,10,7,0,0,5,0,6,2] [9] [] t127343 = true := by
  decide +kernel
def t127342 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t127342_ok : checkTreeNode 11 72 11 [1,3,0,7,0,0,5,0,6,2] [10,9] [] t127342 = true := by
  decide +kernel
def t88124 : CertTree := (.branch false t127404 [(2,t127405),(3,t127406),(4,t127407)])
theorem t88124_ok : checkTreeNode 11 72 10 [1,3,0,0,0,9,5,7,6,2] [] [] t88124 = true := by
  dsimp only [t88124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127404_ok,t127405_ok,t127406_ok,t127407_ok]
  decide +kernel
def t88123 : CertTree := (.branch false t127400 [(2,t127401),(3,t127402),(5,t127403)])
theorem t88123_ok : checkTreeNode 11 72 10 [1,3,0,0,9,0,5,7,6,2] [] [] t88123 = true := by
  dsimp only [t88123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127400_ok,t127401_ok,t127402_ok,t127403_ok]
  decide +kernel
def t88122 : CertTree := (.branch false t127396 [(2,t127397),(4,t127398),(5,t127399)])
theorem t88122_ok : checkTreeNode 11 72 10 [1,3,0,9,0,0,5,7,6,2] [] [] t88122 = true := by
  dsimp only [t88122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127396_ok,t127397_ok,t127398_ok,t127399_ok]
  decide +kernel
def t88121 : CertTree := (.conflictDup 0 3 7 9)
theorem t88121_ok : checkTreeNode 11 72 10 [1,3,9,0,0,0,5,7,6,2] [] [] t88121 = true := by
  decide +kernel
def t88120 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t88120_ok : checkTreeNode 11 72 10 [1,3,0,0,0,0,5,7,6,2] [9] [] t88120 = true := by
  decide +kernel
def t88119 : CertTree := (.branch false t127392 [(2,t127393),(3,t127394),(4,t127395)])
theorem t88119_ok : checkTreeNode 11 72 10 [1,3,0,0,0,7,5,9,6,2] [] [] t88119 = true := by
  dsimp only [t88119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127392_ok,t127393_ok,t127394_ok,t127395_ok]
  decide +kernel
def t88118 : CertTree := (.branch false t127388 [(2,t127389),(3,t127390),(7,t127391)])
theorem t88118_ok : checkTreeNode 11 72 10 [1,3,0,0,9,7,5,0,6,2] [] [] t88118 = true := by
  dsimp only [t88118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127388_ok,t127389_ok,t127390_ok,t127391_ok]
  decide +kernel
def t88117 : CertTree := (.branch false t127384 [(2,t127385),(4,t127386),(7,t127387)])
theorem t88117_ok : checkTreeNode 11 72 10 [1,3,0,9,0,7,5,0,6,2] [] [] t88117 = true := by
  dsimp only [t88117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127384_ok,t127385_ok,t127386_ok,t127387_ok]
  decide +kernel
def t88116 : CertTree := (.conflictDup 1 3 5 7)
theorem t88116_ok : checkTreeNode 11 72 10 [1,3,9,0,0,7,5,0,6,2] [] [] t88116 = true := by
  decide +kernel
def t88115 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t88115_ok : checkTreeNode 11 72 10 [1,3,0,0,0,7,5,0,6,2] [9] [] t88115 = true := by
  decide +kernel
def t88114 : CertTree := (.branch false t127380 [(2,t127381),(3,t127382),(5,t127383)])
theorem t88114_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,5,9,6,2] [] [] t88114 = true := by
  dsimp only [t88114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127380_ok,t127381_ok,t127382_ok,t127383_ok]
  decide +kernel
def t88113 : CertTree := (.branch false t127376 [(2,t127377),(3,t127378),(7,t127379)])
theorem t88113_ok : checkTreeNode 11 72 10 [1,3,0,0,7,9,5,0,6,2] [] [] t88113 = true := by
  dsimp only [t88113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127376_ok,t127377_ok,t127378_ok,t127379_ok]
  decide +kernel
def t88112 : CertTree := (.branch false t127372 [(2,t127373),(5,t127374),(7,t127375)])
theorem t88112_ok : checkTreeNode 11 72 10 [1,3,0,9,7,0,5,0,6,2] [] [] t88112 = true := by
  dsimp only [t88112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127372_ok,t127373_ok,t127374_ok,t127375_ok]
  decide +kernel
def t88111 : CertTree := (.branch false t127368 [(3,t127369),(5,t127370),(7,t127371)])
theorem t88111_ok : checkTreeNode 11 72 10 [1,3,9,0,7,0,5,0,6,2] [] [] t88111 = true := by
  dsimp only [t88111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127368_ok,t127369_ok,t127370_ok,t127371_ok]
  decide +kernel
def t88110 : CertTree := (.branch false t127363 [(2,t127364),(3,t127365),(5,t127366),(7,t127367)])
theorem t88110_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,5,0,6,2] [9] [] t88110 = true := by
  dsimp only [t88110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127363_ok,t127364_ok,t127365_ok,t127366_ok,t127367_ok]
  decide +kernel
def t88109 : CertTree := (.branch false t127359 [(2,t127360),(4,t127361),(5,t127362)])
theorem t88109_ok : checkTreeNode 11 72 10 [1,3,0,7,0,0,5,9,6,2] [] [] t88109 = true := by
  dsimp only [t88109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127359_ok,t127360_ok,t127361_ok,t127362_ok]
  decide +kernel
def t88108 : CertTree := (.branch false t127355 [(2,t127356),(4,t127357),(7,t127358)])
theorem t88108_ok : checkTreeNode 11 72 10 [1,3,0,7,0,9,5,0,6,2] [] [] t88108 = true := by
  dsimp only [t88108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127355_ok,t127356_ok,t127357_ok,t127358_ok]
  decide +kernel
def t88107 : CertTree := (.branch false t127351 [(2,t127352),(5,t127353),(7,t127354)])
theorem t88107_ok : checkTreeNode 11 72 10 [1,3,0,7,9,0,5,0,6,2] [] [] t88107 = true := by
  dsimp only [t88107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127351_ok,t127352_ok,t127353_ok,t127354_ok]
  decide +kernel
def t88106 : CertTree := (.branch false t127347 [(4,t127348),(5,t127349),(7,t127350)])
theorem t88106_ok : checkTreeNode 11 72 10 [1,3,9,7,0,0,5,0,6,2] [] [] t88106 = true := by
  dsimp only [t88106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127347_ok,t127348_ok,t127349_ok,t127350_ok]
  decide +kernel
def t88105 : CertTree := (.branch false t127342 [(2,t127343),(4,t127344),(5,t127345),(7,t127346)])
theorem t88105_ok : checkTreeNode 11 72 10 [1,3,0,7,0,0,5,0,6,2] [9] [] t88105 = true := by
  dsimp only [t88105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127342_ok,t127343_ok,t127344_ok,t127345_ok,t127346_ok]
  decide +kernel
def t52854 : CertTree := (.branch false t88120 [(2,t88121),(3,t88122),(4,t88123),(5,t88124)])
theorem t52854_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,5,7,6,2] [] [] t52854 = true := by
  dsimp only [t52854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88120_ok,t88121_ok,t88122_ok,t88123_ok,t88124_ok]
  decide +kernel
def t52853 : CertTree := (.branch false t88115 [(2,t88116),(3,t88117),(4,t88118),(7,t88119)])
theorem t52853_ok : checkTreeNode 11 72 9 [1,3,0,0,0,7,5,0,6,2] [] [] t52853 = true := by
  dsimp only [t52853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88115_ok,t88116_ok,t88117_ok,t88118_ok,t88119_ok]
  decide +kernel
def t52852 : CertTree := (.branch false t88110 [(2,t88111),(3,t88112),(5,t88113),(7,t88114)])
theorem t52852_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,5,0,6,2] [] [] t52852 = true := by
  dsimp only [t52852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88110_ok,t88111_ok,t88112_ok,t88113_ok,t88114_ok]
  decide +kernel
def t52851 : CertTree := (.branch false t88105 [(2,t88106),(4,t88107),(5,t88108),(7,t88109)])
theorem t52851_ok : checkTreeNode 11 72 9 [1,3,0,7,0,0,5,0,6,2] [] [] t52851 = true := by
  dsimp only [t52851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88105_ok,t88106_ok,t88107_ok,t88108_ok,t88109_ok]
  decide +kernel
def t27024 : CertTree := (.advance 8 10 t52854)
theorem t27024_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,5,7,6,2] [] [] t27024 = true := by
  dsimp only [t27024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52854_ok]
  decide +kernel
def t27023 : CertTree := (.advance 8 10 t52853)
theorem t27023_ok : checkTreeNode 11 72 8 [1,3,0,0,0,7,5,0,6,2] [] [] t27023 = true := by
  dsimp only [t27023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52853_ok]
  decide +kernel
def t27022 : CertTree := (.advance 8 10 t52852)
theorem t27022_ok : checkTreeNode 11 72 8 [1,3,0,0,7,0,5,0,6,2] [] [] t27022 = true := by
  dsimp only [t27022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52852_ok]
  decide +kernel
def t27021 : CertTree := (.advance 8 10 t52851)
theorem t27021_ok : checkTreeNode 11 72 8 [1,3,0,7,0,0,5,0,6,2] [] [] t27021 = true := by
  dsimp only [t27021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52851_ok]
  decide +kernel
def t27020 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t27020_ok : checkTreeNode 11 72 8 [1,3,7,0,0,0,5,0,6,2] [] [] t27020 = true := by
  decide +kernel
def t27019 : CertTree := (.dual 1 [(1,p 0x21081a59218c6)] [])
theorem t27019_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,5,0,6,2] [7] [] t27019 = true := by
  decide +kernel
def t11094 : CertTree := (.dual 10 [(1,p 0x2a52505513cd2c418820c2),(1,p 0x2a525044f34b1c318818c2),(1,p 0x6962108)] [])
theorem t11094_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,0,5,0,2] [6] [] t11094 = true := by
  decide +kernel
def t11093 : CertTree := (.branch false t27019 [(2,t27020),(3,t27021),(4,t27022),(5,t27023),(7,t27024)])
theorem t11093_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,5,0,6,2] [] [] t11093 = true := by
  dsimp only [t11093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27019_ok,t27020_ok,t27021_ok,t27022_ok,t27023_ok,t27024_ok]
  decide +kernel
end Pure11L72
