import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t117732 : CertTree := (.conflictDup 4 6 7 9)
theorem t117732_ok : checkTreeNode 12 85 12 [1,2,0,4,9,10,6,11,8,7,5] [] [] t117732 = true := by
  decide +kernel
def t117731 : CertTree := (.conflictDup 2 4 8 10)
theorem t117731_ok : checkTreeNode 12 85 12 [1,2,11,4,9,10,6,0,8,7,5] [] [] t117731 = true := by
  decide +kernel
def t117730 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t117730_ok : checkTreeNode 12 85 12 [1,2,0,4,9,10,6,0,8,7,5] [11] [] t117730 = true := by
  decide +kernel
def t117729 : CertTree := (.conflictDup 3 5 8 10)
theorem t117729_ok : checkTreeNode 12 85 12 [1,2,0,4,11,6,10,9,8,7,5] [] [] t117729 = true := by
  decide +kernel
def t117728 : CertTree := (.conflictDup 2 4 8 10)
theorem t117728_ok : checkTreeNode 12 85 12 [1,2,11,4,0,6,10,9,8,7,5] [] [] t117728 = true := by
  decide +kernel
def t117727 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t117727_ok : checkTreeNode 12 85 12 [1,2,0,4,0,6,10,9,8,7,5] [11] [] t117727 = true := by
  decide +kernel
def t117726 : CertTree := (.conflictDup 5 7 8 10)
theorem t117726_ok : checkTreeNode 12 85 12 [1,2,0,4,9,6,11,8,10,7,5] [] [] t117726 = true := by
  decide +kernel
def t117725 : CertTree := (.conflictDup 1 4 8 10)
theorem t117725_ok : checkTreeNode 12 85 12 [1,2,11,4,9,6,0,8,10,7,5] [] [] t117725 = true := by
  decide +kernel
def t117724 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t117724_ok : checkTreeNode 12 85 12 [1,2,0,4,9,6,0,8,10,7,5] [11] [] t117724 = true := by
  decide +kernel
def t117723 : CertTree := (.conflictDup 3 6 8 11)
theorem t117723_ok : checkTreeNode 12 85 12 [1,2,0,4,11,6,8,10,9,7,5] [] [] t117723 = true := by
  decide +kernel
def t117722 : CertTree := (.conflictDup 0 4 6 8)
theorem t117722_ok : checkTreeNode 12 85 12 [1,2,11,4,0,6,8,10,9,7,5] [] [] t117722 = true := by
  decide +kernel
def t117721 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t117721_ok : checkTreeNode 12 85 12 [1,2,0,4,0,6,8,10,9,7,5] [11] [] t117721 = true := by
  decide +kernel
def t117720 : CertTree := (.conflictDup 3 6 6 8)
theorem t117720_ok : checkTreeNode 12 85 12 [1,2,0,4,9,6,8,11,10,7,5] [] [] t117720 = true := by
  decide +kernel
def t117719 : CertTree := (.conflictDup 1 4 8 10)
theorem t117719_ok : checkTreeNode 12 85 12 [1,2,11,4,9,6,8,0,10,7,5] [] [] t117719 = true := by
  decide +kernel
def t117718 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t117718_ok : checkTreeNode 12 85 12 [1,2,0,4,9,6,8,0,10,7,5] [11] [] t117718 = true := by
  decide +kernel
def t79045 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79045_ok : checkTreeNode 12 85 11 [1,2,0,4,9,0,6,10,8,7,5] [] [] t79045 = true := by
  decide +kernel
def t79044 : CertTree := (.branch false t117730 [(2,t117731),(7,t117732)])
theorem t79044_ok : checkTreeNode 12 85 11 [1,2,0,4,9,10,6,0,8,7,5] [] [] t79044 = true := by
  dsimp only [t79044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117730_ok,t117731_ok,t117732_ok]
  decide +kernel
def t79043 : CertTree := (.conflictDup 1 3 9 11)
theorem t79043_ok : checkTreeNode 12 85 11 [1,2,10,4,9,0,6,0,8,7,5] [] [] t79043 = true := by
  decide +kernel
def t79042 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79042_ok : checkTreeNode 12 85 11 [1,2,0,4,9,0,6,0,8,7,5] [10] [] t79042 = true := by
  decide +kernel
def t79041 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t79041_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,6,8,10,7,5] [] [] t79041 = true := by
  decide +kernel
def t79040 : CertTree := (.conflictDup 3 5 6 8)
theorem t79040_ok : checkTreeNode 12 85 11 [1,2,0,4,10,9,6,8,0,7,5] [] [] t79040 = true := by
  decide +kernel
def t79039 : CertTree := (.conflictDup 1 3 9 11)
theorem t79039_ok : checkTreeNode 12 85 11 [1,2,10,4,0,9,6,8,0,7,5] [] [] t79039 = true := by
  decide +kernel
def t79038 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79038_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,6,8,0,7,5] [10] [] t79038 = true := by
  decide +kernel
def t79037 : CertTree := (.conflictDup 6 8 8 10)
theorem t79037_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,6,10,9,7,5] [] [] t79037 = true := by
  decide +kernel
def t79036 : CertTree := (.conflictDup 3 5 5 7)
theorem t79036_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,6,0,9,7,5] [] [] t79036 = true := by
  decide +kernel
def t79035 : CertTree := (.conflictDup 1 3 9 11)
theorem t79035_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,6,0,9,7,5] [] [] t79035 = true := by
  decide +kernel
def t79034 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79034_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,6,0,9,7,5] [10] [] t79034 = true := by
  decide +kernel
def t79033 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t79033_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,6,9,10,7,5] [] [] t79033 = true := by
  decide +kernel
def t79032 : CertTree := (.conflictDup 3 5 5 7)
theorem t79032_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,6,9,0,7,5] [] [] t79032 = true := by
  decide +kernel
def t79031 : CertTree := (.conflictDup 1 3 9 11)
theorem t79031_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,6,9,0,7,5] [] [] t79031 = true := by
  decide +kernel
def t79030 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79030_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,6,9,0,7,5] [10] [] t79030 = true := by
  decide +kernel
def t79029 : CertTree := (.conflictDup 4 6 8 10)
theorem t79029_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,6,0,10,7,5] [] [] t79029 = true := by
  decide +kernel
def t79028 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79028_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,6,10,0,7,5] [] [] t79028 = true := by
  decide +kernel
def t79027 : CertTree := (.conflictDup 1 3 9 11)
theorem t79027_ok : checkTreeNode 12 85 11 [1,2,10,4,9,8,6,0,0,7,5] [] [] t79027 = true := by
  decide +kernel
def t79026 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79026_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,6,0,0,7,5] [10] [] t79026 = true := by
  decide +kernel
def t79025 : CertTree := (.branch false t117727 [(2,t117728),(4,t117729)])
theorem t79025_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,10,9,8,7,5] [] [] t79025 = true := by
  dsimp only [t79025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117727_ok,t117728_ok,t117729_ok]
  decide +kernel
def t79024 : CertTree := (.conflictDup 3 6 8 11)
theorem t79024_ok : checkTreeNode 12 85 11 [1,2,0,4,10,6,0,9,8,7,5] [] [] t79024 = true := by
  decide +kernel
def t79023 : CertTree := (.conflictDup 1 3 9 11)
theorem t79023_ok : checkTreeNode 12 85 11 [1,2,10,4,0,6,0,9,8,7,5] [] [] t79023 = true := by
  decide +kernel
def t79022 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79022_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,0,9,8,7,5] [10] [] t79022 = true := by
  decide +kernel
def t79021 : CertTree := (.conflictDup 5 7 8 10)
theorem t79021_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,10,8,9,7,5] [] [] t79021 = true := by
  decide +kernel
def t79020 : CertTree := (.conflictDup 4 6 8 10)
theorem t79020_ok : checkTreeNode 12 85 11 [1,2,0,4,10,6,0,8,9,7,5] [] [] t79020 = true := by
  decide +kernel
def t79019 : CertTree := (.conflictDup 1 3 9 11)
theorem t79019_ok : checkTreeNode 12 85 11 [1,2,10,4,0,6,0,8,9,7,5] [] [] t79019 = true := by
  decide +kernel
def t79018 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79018_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,0,8,9,7,5] [10] [] t79018 = true := by
  decide +kernel
def t79017 : CertTree := (.conflictDup 6 8 8 10)
theorem t79017_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,9,8,10,7,5] [] [] t79017 = true := by
  decide +kernel
def t79016 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79016_ok : checkTreeNode 12 85 11 [1,2,0,4,10,6,9,8,0,7,5] [] [] t79016 = true := by
  decide +kernel
def t79015 : CertTree := (.conflictDup 1 3 9 11)
theorem t79015_ok : checkTreeNode 12 85 11 [1,2,10,4,0,6,9,8,0,7,5] [] [] t79015 = true := by
  decide +kernel
def t79014 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79014_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,9,8,0,7,5] [10] [] t79014 = true := by
  decide +kernel
def t79013 : CertTree := (.branch false t117724 [(2,t117725),(6,t117726)])
theorem t79013_ok : checkTreeNode 12 85 11 [1,2,0,4,9,6,0,8,10,7,5] [] [] t79013 = true := by
  dsimp only [t79013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117724_ok,t117725_ok,t117726_ok]
  decide +kernel
def t79012 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79012_ok : checkTreeNode 12 85 11 [1,2,0,4,9,6,10,8,0,7,5] [] [] t79012 = true := by
  decide +kernel
def t79011 : CertTree := (.conflictDup 1 3 9 11)
theorem t79011_ok : checkTreeNode 12 85 11 [1,2,10,4,9,6,0,8,0,7,5] [] [] t79011 = true := by
  decide +kernel
def t79010 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79010_ok : checkTreeNode 12 85 11 [1,2,0,4,9,6,0,8,0,7,5] [10] [] t79010 = true := by
  decide +kernel
def t79009 : CertTree := (.branch false t117721 [(2,t117722),(4,t117723)])
theorem t79009_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,8,10,9,7,5] [] [] t79009 = true := by
  dsimp only [t79009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117721_ok,t117722_ok,t117723_ok]
  decide +kernel
def t79008 : CertTree := (.conflictDup 4 6 8 10)
theorem t79008_ok : checkTreeNode 12 85 11 [1,2,0,4,10,6,8,0,9,7,5] [] [] t79008 = true := by
  decide +kernel
def t79007 : CertTree := (.conflictDup 1 3 9 11)
theorem t79007_ok : checkTreeNode 12 85 11 [1,2,10,4,0,6,8,0,9,7,5] [] [] t79007 = true := by
  decide +kernel
def t79006 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79006_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,8,0,9,7,5] [10] [] t79006 = true := by
  decide +kernel
def t79005 : CertTree := (.conflictDup 6 8 8 10)
theorem t79005_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,8,9,10,7,5] [] [] t79005 = true := by
  decide +kernel
def t79004 : CertTree := (.conflictDup 3 5 5 7)
theorem t79004_ok : checkTreeNode 12 85 11 [1,2,0,4,10,6,8,9,0,7,5] [] [] t79004 = true := by
  decide +kernel
def t79003 : CertTree := (.conflictDup 1 3 9 11)
theorem t79003_ok : checkTreeNode 12 85 11 [1,2,10,4,0,6,8,9,0,7,5] [] [] t79003 = true := by
  decide +kernel
def t79002 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79002_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,8,9,0,7,5] [10] [] t79002 = true := by
  decide +kernel
def t79001 : CertTree := (.branch false t117718 [(2,t117719),(7,t117720)])
theorem t79001_ok : checkTreeNode 12 85 11 [1,2,0,4,9,6,8,0,10,7,5] [] [] t79001 = true := by
  dsimp only [t79001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117718_ok,t117719_ok,t117720_ok]
  decide +kernel
def t79000 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79000_ok : checkTreeNode 12 85 11 [1,2,0,4,9,6,8,10,0,7,5] [] [] t79000 = true := by
  decide +kernel
def t78999 : CertTree := (.conflictDup 1 3 9 11)
theorem t78999_ok : checkTreeNode 12 85 11 [1,2,10,4,9,6,8,0,0,7,5] [] [] t78999 = true := by
  decide +kernel
def t78998 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t78998_ok : checkTreeNode 12 85 11 [1,2,0,4,9,6,8,0,0,7,5] [10] [] t78998 = true := by
  decide +kernel
def t78997 : CertTree := (.conflictDup 5 7 7 9)
theorem t78997_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,10,9,7,8,5] [] [] t78997 = true := by
  decide +kernel
def t78996 : CertTree := (.conflictDup 3 6 8 11)
theorem t78996_ok : checkTreeNode 12 85 11 [1,2,0,4,10,6,0,9,7,8,5] [] [] t78996 = true := by
  decide +kernel
def t78995 : CertTree := (.conflictDup 0 3 9 11)
theorem t78995_ok : checkTreeNode 12 85 11 [1,2,10,4,0,6,0,9,7,8,5] [] [] t78995 = true := by
  decide +kernel
def t78994 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78994_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,0,9,7,8,5] [10] [] t78994 = true := by
  decide +kernel
def t78993 : CertTree := (.conflictDup 5 7 8 10)
theorem t78993_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,10,8,7,9,5] [] [] t78993 = true := by
  decide +kernel
def t78992 : CertTree := (.conflictDup 3 5 9 11)
theorem t78992_ok : checkTreeNode 12 85 11 [1,2,0,4,10,6,0,8,7,9,5] [] [] t78992 = true := by
  decide +kernel
def t78991 : CertTree := (.conflictDup 2 4 9 11)
theorem t78991_ok : checkTreeNode 12 85 11 [1,2,10,4,0,6,0,8,7,9,5] [] [] t78991 = true := by
  decide +kernel
def t78990 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78990_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,0,8,7,9,5] [10] [] t78990 = true := by
  decide +kernel
def t78989 : CertTree := (.conflictDup 6 8 8 10)
theorem t78989_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,10,7,9,8,5] [] [] t78989 = true := by
  decide +kernel
def t78988 : CertTree := (.conflictDup 4 6 7 9)
theorem t78988_ok : checkTreeNode 12 85 11 [1,2,0,4,10,6,0,7,9,8,5] [] [] t78988 = true := by
  decide +kernel
def t78987 : CertTree := (.conflictDup 0 3 9 11)
theorem t78987_ok : checkTreeNode 12 85 11 [1,2,10,4,0,6,0,7,9,8,5] [] [] t78987 = true := by
  decide +kernel
def t78986 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78986_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,0,7,9,8,5] [10] [] t78986 = true := by
  decide +kernel
def t78985 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t78985_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,9,7,10,8,5] [] [] t78985 = true := by
  decide +kernel
def t78984 : CertTree := (.conflictDup 4 6 6 8)
theorem t78984_ok : checkTreeNode 12 85 11 [1,2,0,4,10,6,9,7,0,8,5] [] [] t78984 = true := by
  decide +kernel
def t78983 : CertTree := (.conflictDup 0 3 9 11)
theorem t78983_ok : checkTreeNode 12 85 11 [1,2,10,4,0,6,9,7,0,8,5] [] [] t78983 = true := by
  decide +kernel
def t78982 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t78982_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,9,7,0,8,5] [10] [] t78982 = true := by
  decide +kernel
def t78981 : CertTree := (.conflictDup 6 8 8 10)
theorem t78981_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,10,7,8,9,5] [] [] t78981 = true := by
  decide +kernel
def t78980 : CertTree := (.conflictDup 3 5 9 11)
theorem t78980_ok : checkTreeNode 12 85 11 [1,2,0,4,10,6,0,7,8,9,5] [] [] t78980 = true := by
  decide +kernel
def t78979 : CertTree := (.conflictDup 2 4 9 11)
theorem t78979_ok : checkTreeNode 12 85 11 [1,2,10,4,0,6,0,7,8,9,5] [] [] t78979 = true := by
  decide +kernel
def t78978 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78978_ok : checkTreeNode 12 85 11 [1,2,0,4,0,6,0,7,8,9,5] [10] [] t78978 = true := by
  decide +kernel
def t43128 : CertTree := (.conflictDup 6 8 8 10)
theorem t43128_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,6,9,8,7,5] [] [] t43128 = true := by
  decide +kernel
def t43127 : CertTree := (.conflictDup 5 7 8 10)
theorem t43127_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,6,0,8,7,5] [] [] t43127 = true := by
  decide +kernel
def t43126 : CertTree := (.branch false t79042 [(2,t79043),(5,t79044),(7,t79045)])
theorem t43126_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,6,0,8,7,5] [] [] t43126 = true := by
  dsimp only [t43126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79042_ok,t79043_ok,t79044_ok,t79045_ok]
  decide +kernel
def t43125 : CertTree := (.conflictDup 0 3 9 11)
theorem t43125_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,6,0,8,7,5] [] [] t43125 = true := by
  decide +kernel
def t43124 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t43124_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,6,0,8,7,5] [9] [] t43124 = true := by
  decide +kernel
def t43123 : CertTree := (.dual 9999 [(435,p 0xaa241482c518828c2),(869,p 0x89e31482c418820c2)] [])
theorem t43123_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,6,8,9,7,5] [] [] t43123 = true := by
  decide +kernel
def t43122 : CertTree := (.branch false t79038 [(2,t79039),(4,t79040),(8,t79041)])
theorem t43122_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,6,8,0,7,5] [] [] t43122 = true := by
  dsimp only [t43122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79038_ok,t79039_ok,t79040_ok,t79041_ok]
  decide +kernel
def t43121 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t43121_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,6,8,0,7,5] [] [] t43121 = true := by
  decide +kernel
def t43120 : CertTree := (.conflictDup 0 3 9 11)
theorem t43120_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,6,8,0,7,5] [] [] t43120 = true := by
  decide +kernel
def t43119 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t43119_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,6,8,0,7,5] [9] [] t43119 = true := by
  decide +kernel
def t43118 : CertTree := (.branch false t79034 [(2,t79035),(4,t79036),(7,t79037)])
theorem t43118_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,6,0,9,7,5] [] [] t43118 = true := by
  dsimp only [t43118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79034_ok,t79035_ok,t79036_ok,t79037_ok]
  decide +kernel
def t43117 : CertTree := (.branch false t79030 [(2,t79031),(4,t79032),(8,t79033)])
theorem t43117_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,6,9,0,7,5] [] [] t43117 = true := by
  dsimp only [t43117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79030_ok,t79031_ok,t79032_ok,t79033_ok]
  decide +kernel
def t43116 : CertTree := (.branch false t79026 [(2,t79027),(7,t79028),(8,t79029)])
theorem t43116_ok : checkTreeNode 12 85 10 [1,2,0,4,9,8,6,0,0,7,5] [] [] t43116 = true := by
  dsimp only [t43116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79026_ok,t79027_ok,t79028_ok,t79029_ok]
  decide +kernel
def t43115 : CertTree := (.conflictDup 0 3 9 11)
theorem t43115_ok : checkTreeNode 12 85 10 [1,2,9,4,0,8,6,0,0,7,5] [] [] t43115 = true := by
  decide +kernel
def t43114 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t43114_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,6,0,0,7,5] [9] [] t43114 = true := by
  decide +kernel
def t43113 : CertTree := (.conflictDup 6 8 8 10)
theorem t43113_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,6,9,7,8,5] [] [] t43113 = true := by
  decide +kernel
def t43112 : CertTree := (.conflictDup 5 7 8 10)
theorem t43112_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,6,0,7,8,5] [] [] t43112 = true := by
  decide +kernel
def t43111 : CertTree := (.conflictDup 3 5 9 11)
theorem t43111_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,6,0,7,8,5] [] [] t43111 = true := by
  decide +kernel
def t43110 : CertTree := (.conflictDup 2 4 9 11)
theorem t43110_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,6,0,7,8,5] [] [] t43110 = true := by
  decide +kernel
def t43109 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t43109_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,6,0,7,8,5] [9] [] t43109 = true := by
  decide +kernel
def t43108 : CertTree := (.conflictDup 5 7 9 11)
theorem t43108_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,6,0,7,9,5] [] [] t43108 = true := by
  decide +kernel
def t43107 : CertTree := (.dual 9996 [(333,p 0xb96a48b5205a8e2d4626414834618830c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t43107_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,6,9,7,0,5] [] [] t43107 = true := by
  decide +kernel
def t43106 : CertTree := (.dual 9998 [(833,p 0xb96a4972d07128308414420834618830c2),(3334,p 0x5294)] [])
theorem t43106_ok : checkTreeNode 12 85 10 [1,2,0,4,9,8,6,0,7,0,5] [] [] t43106 = true := by
  decide +kernel
def t43105 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t43105_ok : checkTreeNode 12 85 10 [1,2,9,4,0,8,6,0,7,0,5] [] [] t43105 = true := by
  decide +kernel
def t43104 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t43104_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,6,0,7,0,5] [9] [] t43104 = true := by
  decide +kernel
def t43103 : CertTree := (.branch false t79022 [(2,t79023),(4,t79024),(6,t79025)])
theorem t43103_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,0,9,8,7,5] [] [] t43103 = true := by
  dsimp only [t43103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79022_ok,t79023_ok,t79024_ok,t79025_ok]
  decide +kernel
def t43102 : CertTree := (.conflictDup 5 7 8 10)
theorem t43102_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,9,0,8,7,5] [] [] t43102 = true := by
  decide +kernel
def t43101 : CertTree := (.conflictDup 4 6 8 10)
theorem t43101_ok : checkTreeNode 12 85 10 [1,2,0,4,9,6,0,0,8,7,5] [] [] t43101 = true := by
  decide +kernel
def t43100 : CertTree := (.conflictDup 0 3 9 11)
theorem t43100_ok : checkTreeNode 12 85 10 [1,2,9,4,0,6,0,0,8,7,5] [] [] t43100 = true := by
  decide +kernel
def t43099 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43099_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,0,0,8,7,5] [9] [] t43099 = true := by
  decide +kernel
def t43098 : CertTree := (.branch false t79018 [(2,t79019),(4,t79020),(6,t79021)])
theorem t43098_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,0,8,9,7,5] [] [] t43098 = true := by
  dsimp only [t43098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79018_ok,t79019_ok,t79020_ok,t79021_ok]
  decide +kernel
def t43097 : CertTree := (.branch false t79014 [(2,t79015),(4,t79016),(8,t79017)])
theorem t43097_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,9,8,0,7,5] [] [] t43097 = true := by
  dsimp only [t43097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79014_ok,t79015_ok,t79016_ok,t79017_ok]
  decide +kernel
def t43096 : CertTree := (.branch false t79010 [(2,t79011),(6,t79012),(8,t79013)])
theorem t43096_ok : checkTreeNode 12 85 10 [1,2,0,4,9,6,0,8,0,7,5] [] [] t43096 = true := by
  dsimp only [t43096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79010_ok,t79011_ok,t79012_ok,t79013_ok]
  decide +kernel
def t43095 : CertTree := (.conflictDup 0 3 9 11)
theorem t43095_ok : checkTreeNode 12 85 10 [1,2,9,4,0,6,0,8,0,7,5] [] [] t43095 = true := by
  decide +kernel
def t43094 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43094_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,0,8,0,7,5] [9] [] t43094 = true := by
  decide +kernel
def t43093 : CertTree := (.branch false t79006 [(2,t79007),(4,t79008),(7,t79009)])
theorem t43093_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,8,0,9,7,5] [] [] t43093 = true := by
  dsimp only [t43093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79006_ok,t79007_ok,t79008_ok,t79009_ok]
  decide +kernel
def t43092 : CertTree := (.branch false t79002 [(2,t79003),(4,t79004),(8,t79005)])
theorem t43092_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,8,9,0,7,5] [] [] t43092 = true := by
  dsimp only [t43092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79002_ok,t79003_ok,t79004_ok,t79005_ok]
  decide +kernel
def t43091 : CertTree := (.branch false t78998 [(2,t78999),(7,t79000),(8,t79001)])
theorem t43091_ok : checkTreeNode 12 85 10 [1,2,0,4,9,6,8,0,0,7,5] [] [] t43091 = true := by
  dsimp only [t43091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78998_ok,t78999_ok,t79000_ok,t79001_ok]
  decide +kernel
def t43090 : CertTree := (.conflictDup 0 3 9 11)
theorem t43090_ok : checkTreeNode 12 85 10 [1,2,9,4,0,6,8,0,0,7,5] [] [] t43090 = true := by
  decide +kernel
def t43089 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t43089_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,8,0,0,7,5] [9] [] t43089 = true := by
  decide +kernel
def t43088 : CertTree := (.branch false t78994 [(2,t78995),(4,t78996),(6,t78997)])
theorem t43088_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,0,9,7,8,5] [] [] t43088 = true := by
  dsimp only [t43088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78994_ok,t78995_ok,t78996_ok,t78997_ok]
  decide +kernel
def t43087 : CertTree := (.conflictDup 5 7 8 10)
theorem t43087_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,9,0,7,8,5] [] [] t43087 = true := by
  decide +kernel
def t43086 : CertTree := (.conflictDup 3 5 9 11)
theorem t43086_ok : checkTreeNode 12 85 10 [1,2,0,4,9,6,0,0,7,8,5] [] [] t43086 = true := by
  decide +kernel
def t43085 : CertTree := (.conflictDup 2 4 9 11)
theorem t43085_ok : checkTreeNode 12 85 10 [1,2,9,4,0,6,0,0,7,8,5] [] [] t43085 = true := by
  decide +kernel
def t43084 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43084_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,0,0,7,8,5] [9] [] t43084 = true := by
  decide +kernel
def t43083 : CertTree := (.branch false t78990 [(2,t78991),(4,t78992),(6,t78993)])
theorem t43083_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,0,8,7,9,5] [] [] t43083 = true := by
  dsimp only [t43083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78990_ok,t78991_ok,t78992_ok,t78993_ok]
  decide +kernel
def t43082 : CertTree := (.conflictDup 5 7 7 9)
theorem t43082_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,9,8,7,0,5] [] [] t43082 = true := by
  decide +kernel
def t43081 : CertTree := (.conflictDup 4 6 7 9)
theorem t43081_ok : checkTreeNode 12 85 10 [1,2,0,4,9,6,0,8,7,0,5] [] [] t43081 = true := by
  decide +kernel
def t43080 : CertTree := (.conflictDup 1 4 7 9)
theorem t43080_ok : checkTreeNode 12 85 10 [1,2,9,4,0,6,0,8,7,0,5] [] [] t43080 = true := by
  decide +kernel
def t43079 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t43079_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,0,8,7,0,5] [9] [] t43079 = true := by
  decide +kernel
def t43078 : CertTree := (.conflictDup 5 7 9 11)
theorem t43078_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,8,0,7,9,5] [] [] t43078 = true := by
  decide +kernel
def t43077 : CertTree := (.dual 10002 [(294,p 0xb96a48b5205a8e2d4626414834618830c2),(882,p 0x2e5a922d481e314824418820c2),(295,p 0x2e5a922d481a314824318818c2)] [])
theorem t43077_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,8,9,7,0,5] [] [] t43077 = true := by
  decide +kernel
def t43076 : CertTree := (.dual 9998 [(833,p 0xb96a4972d07128308414420834618830c2),(3334,p 0x5294)] [])
theorem t43076_ok : checkTreeNode 12 85 10 [1,2,0,4,9,6,8,0,7,0,5] [] [] t43076 = true := by
  decide +kernel
def t43075 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t43075_ok : checkTreeNode 12 85 10 [1,2,9,4,0,6,8,0,7,0,5] [] [] t43075 = true := by
  decide +kernel
def t43074 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t43074_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,8,0,7,0,5] [9] [] t43074 = true := by
  decide +kernel
def t43073 : CertTree := (.branch false t78986 [(2,t78987),(4,t78988),(6,t78989)])
theorem t43073_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,0,7,9,8,5] [] [] t43073 = true := by
  dsimp only [t43073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78986_ok,t78987_ok,t78988_ok,t78989_ok]
  decide +kernel
def t43072 : CertTree := (.branch false t78982 [(2,t78983),(4,t78984),(8,t78985)])
theorem t43072_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,9,7,0,8,5] [] [] t43072 = true := by
  dsimp only [t43072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78982_ok,t78983_ok,t78984_ok,t78985_ok]
  decide +kernel
def t43071 : CertTree := (.conflictDup 3 5 9 11)
theorem t43071_ok : checkTreeNode 12 85 10 [1,2,0,4,9,6,0,7,0,8,5] [] [] t43071 = true := by
  decide +kernel
def t43070 : CertTree := (.conflictDup 2 4 9 11)
theorem t43070_ok : checkTreeNode 12 85 10 [1,2,9,4,0,6,0,7,0,8,5] [] [] t43070 = true := by
  decide +kernel
def t43069 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43069_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,0,7,0,8,5] [9] [] t43069 = true := by
  decide +kernel
def t43068 : CertTree := (.branch false t78978 [(2,t78979),(4,t78980),(6,t78981)])
theorem t43068_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,0,7,8,9,5] [] [] t43068 = true := by
  dsimp only [t43068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78978_ok,t78979_ok,t78980_ok,t78981_ok]
  decide +kernel
def t43067 : CertTree := (.conflictDup 5 7 7 9)
theorem t43067_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,9,7,8,0,5] [] [] t43067 = true := by
  decide +kernel
def t43066 : CertTree := (.conflictDup 4 6 7 9)
theorem t43066_ok : checkTreeNode 12 85 10 [1,2,0,4,9,6,0,7,8,0,5] [] [] t43066 = true := by
  decide +kernel
def t43065 : CertTree := (.conflictDup 1 4 7 9)
theorem t43065_ok : checkTreeNode 12 85 10 [1,2,9,4,0,6,0,7,8,0,5] [] [] t43065 = true := by
  decide +kernel
def t43064 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t43064_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,0,7,8,0,5] [9] [] t43064 = true := by
  decide +kernel
def t21698 : CertTree := (.branch false t43124 [(2,t43125),(4,t43126),(5,t43127),(7,t43128)])
theorem t21698_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,6,0,8,7,5] [] [] t21698 = true := by
  dsimp only [t21698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43124_ok,t43125_ok,t43126_ok,t43127_ok,t43128_ok]
  decide +kernel
def t21697 : CertTree := (.branch false t43119 [(2,t43120),(4,t43121),(5,t43122),(8,t43123)])
theorem t21697_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,6,8,0,7,5] [] [] t21697 = true := by
  dsimp only [t21697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43119_ok,t43120_ok,t43121_ok,t43122_ok,t43123_ok]
  decide +kernel
def t21696 : CertTree := (.branch false t43114 [(2,t43115),(4,t43116),(7,t43117),(8,t43118)])
theorem t21696_ok : checkTreeNode 12 85 9 [1,2,0,4,0,8,6,0,0,7,5] [] [] t21696 = true := by
  dsimp only [t21696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43114_ok,t43115_ok,t43116_ok,t43117_ok,t43118_ok]
  decide +kernel
def t21695 : CertTree := (.conflictDup 3 5 9 11)
theorem t21695_ok : checkTreeNode 12 85 9 [1,2,0,4,8,0,6,0,0,7,5] [] [] t21695 = true := by
  decide +kernel
def t21694 : CertTree := (.conflictDup 2 4 9 11)
theorem t21694_ok : checkTreeNode 12 85 9 [1,2,8,4,0,0,6,0,0,7,5] [] [] t21694 = true := by
  decide +kernel
def t21693 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t21693_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,6,0,0,7,5] [8] [] t21693 = true := by
  decide +kernel
def t21692 : CertTree := (.branch false t43109 [(2,t43110),(4,t43111),(5,t43112),(7,t43113)])
theorem t21692_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,6,0,7,8,5] [] [] t21692 = true := by
  dsimp only [t21692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43109_ok,t43110_ok,t43111_ok,t43112_ok,t43113_ok]
  decide +kernel
def t21691 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e314824418820c2)] [])
theorem t21691_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,6,8,7,0,5] [] [] t21691 = true := by
  decide +kernel
def t21690 : CertTree := (.branch false t43104 [(2,t43105),(4,t43106),(7,t43107),(9,t43108)])
theorem t21690_ok : checkTreeNode 12 85 9 [1,2,0,4,0,8,6,0,7,0,5] [] [] t21690 = true := by
  dsimp only [t21690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43104_ok,t43105_ok,t43106_ok,t43107_ok,t43108_ok]
  decide +kernel
def t21689 : CertTree := (.dual 10003 [(769,p 0x172d492e5a0e4c8314398834518828c2),(257,p 0x172d492a4a0e44731439882c518828c2),(512,p 0xa528318c)] [])
theorem t21689_ok : checkTreeNode 12 85 9 [1,2,0,4,8,0,6,0,7,0,5] [] [] t21689 = true := by
  decide +kernel
def t21688 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t21688_ok : checkTreeNode 12 85 9 [1,2,8,4,0,0,6,0,7,0,5] [] [] t21688 = true := by
  decide +kernel
def t21687 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t21687_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,6,0,7,0,5] [8] [] t21687 = true := by
  decide +kernel
def t21686 : CertTree := (.conflictDup 5 7 9 11)
theorem t21686_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,6,0,0,8,5] [] [] t21686 = true := by
  decide +kernel
def t21685 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t21685_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,6,0,8,0,5] [] [] t21685 = true := by
  decide +kernel
def t21684 : CertTree := (.dual 10000 [(290,p 0x175cb4a05a4e292622414834618830c2),(145,p 0x175cb4a05a4e29262241482c518828c2),(869,p 0xbae525025271e314824418820c2)] [])
theorem t21684_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,6,8,0,0,5] [] [] t21684 = true := by
  decide +kernel
def t21683 : CertTree := (.dual 10002 [(238,p 0x175d72d0716830941442083c718838c2),(714,p 0x5d754941c4a0c24418820c2),(358,p 0x5d74c841c420c24418820c2),(476,p 0x2a4a52),(2143,p 0x5294)] [])
theorem t21683_ok : checkTreeNode 12 85 9 [1,2,0,4,8,7,6,0,0,0,5] [] [] t21683 = true := by
  decide +kernel
def t21682 : CertTree := (.dual 48 [(2,p 0x175d72d071283111ca40c51852882942),(1,p 0x5d75c941c420c3c62902946),(2,p 0x2ebae420e21061e3148),(3,p 0x175d121071a2948),(1,p 0x16a508420294a)] [])
theorem t21682_ok : checkTreeNode 12 85 9 [1,2,8,4,0,7,6,0,0,0,5] [] [] t21682 = true := by
  decide +kernel
def t21681 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t21681_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,6,0,0,0,5] [8] [] t21681 = true := by
  decide +kernel
def t21680 : CertTree := (.branch false t43099 [(2,t43100),(4,t43101),(6,t43102),(7,t43103)])
theorem t21680_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,0,0,8,7,5] [] [] t21680 = true := by
  dsimp only [t21680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43099_ok,t43100_ok,t43101_ok,t43102_ok,t43103_ok]
  decide +kernel
def t21679 : CertTree := (.branch false t43094 [(2,t43095),(4,t43096),(6,t43097),(8,t43098)])
theorem t21679_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,0,8,0,7,5] [] [] t21679 = true := by
  dsimp only [t21679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43094_ok,t43095_ok,t43096_ok,t43097_ok,t43098_ok]
  decide +kernel
def t21678 : CertTree := (.branch false t43089 [(2,t43090),(4,t43091),(7,t43092),(8,t43093)])
theorem t21678_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,8,0,0,7,5] [] [] t21678 = true := by
  dsimp only [t21678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43089_ok,t43090_ok,t43091_ok,t43092_ok,t43093_ok]
  decide +kernel
def t21677 : CertTree := (.conflictDup 3 5 9 11)
theorem t21677_ok : checkTreeNode 12 85 9 [1,2,0,4,8,6,0,0,0,7,5] [] [] t21677 = true := by
  decide +kernel
def t21676 : CertTree := (.conflictDup 2 4 9 11)
theorem t21676_ok : checkTreeNode 12 85 9 [1,2,8,4,0,6,0,0,0,7,5] [] [] t21676 = true := by
  decide +kernel
def t21675 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t21675_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,0,0,0,7,5] [8] [] t21675 = true := by
  decide +kernel
def t21674 : CertTree := (.branch false t43084 [(2,t43085),(4,t43086),(6,t43087),(7,t43088)])
theorem t21674_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,0,0,7,8,5] [] [] t21674 = true := by
  dsimp only [t21674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43084_ok,t43085_ok,t43086_ok,t43087_ok,t43088_ok]
  decide +kernel
def t21673 : CertTree := (.branch false t43079 [(2,t43080),(4,t43081),(6,t43082),(9,t43083)])
theorem t21673_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,0,8,7,0,5] [] [] t21673 = true := by
  dsimp only [t21673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43079_ok,t43080_ok,t43081_ok,t43082_ok,t43083_ok]
  decide +kernel
def t21672 : CertTree := (.branch false t43074 [(2,t43075),(4,t43076),(7,t43077),(9,t43078)])
theorem t21672_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,8,0,7,0,5] [] [] t21672 = true := by
  dsimp only [t21672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43074_ok,t43075_ok,t43076_ok,t43077_ok,t43078_ok]
  decide +kernel
def t21671 : CertTree := (.dual 9997 [(833,p 0x172d492ea92730839441c834618830c2),(834,p 0x2d4a2239ce)] [])
theorem t21671_ok : checkTreeNode 12 85 9 [1,2,0,4,8,6,0,0,7,0,5] [] [] t21671 = true := by
  decide +kernel
def t21670 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t21670_ok : checkTreeNode 12 85 9 [1,2,8,4,0,6,0,0,7,0,5] [] [] t21670 = true := by
  decide +kernel
def t21669 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t21669_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,0,0,7,0,5] [8] [] t21669 = true := by
  decide +kernel
def t21668 : CertTree := (.branch false t43069 [(2,t43070),(4,t43071),(6,t43072),(8,t43073)])
theorem t21668_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,0,7,0,8,5] [] [] t21668 = true := by
  dsimp only [t21668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43069_ok,t43070_ok,t43071_ok,t43072_ok,t43073_ok]
  decide +kernel
def t21667 : CertTree := (.branch false t43064 [(2,t43065),(4,t43066),(6,t43067),(9,t43068)])
theorem t21667_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,0,7,8,0,5] [] [] t21667 = true := by
  dsimp only [t21667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43064_ok,t43065_ok,t43066_ok,t43067_ok,t43068_ok]
  decide +kernel
def t21666 : CertTree := (.dual 10000 [(290,p 0x175cb4a05a4e292622414834618830c2),(145,p 0x175cb4a05a4e29262241482c518828c2),(869,p 0xbae525025271e314824418820c2)] [])
theorem t21666_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,8,7,0,0,5] [] [] t21666 = true := by
  decide +kernel
def t21665 : CertTree := (.dual 9997 [(833,p 0x175cb4a0a92730839441c834618830c2),(2500,p 0x2a4a52)] [])
theorem t21665_ok : checkTreeNode 12 85 9 [1,2,0,4,8,6,0,7,0,0,5] [] [] t21665 = true := by
  decide +kernel
def t21664 : CertTree := (.dual 48 [(2,p 0x175cb4a0b9273111ca40c51852882942),(1,p 0x5d72d282641cc3c62902946),(2,p 0x2eb96941120e61e3148),(3,p 0xb9694911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t21664_ok : checkTreeNode 12 85 9 [1,2,8,4,0,6,0,7,0,0,5] [] [] t21664 = true := by
  decide +kernel
def t21663 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t21663_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,0,7,0,0,5] [8] [] t21663 = true := by
  decide +kernel
def t21662 : CertTree := (.conflictDup 5 7 9 11)
theorem t21662_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,7,0,0,8,5] [] [] t21662 = true := by
  decide +kernel
def t21661 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t21661_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,7,0,8,0,5] [] [] t21661 = true := by
  decide +kernel
def t21660 : CertTree := (.dual 10000 [(290,p 0x175cb4a05a4e292622414834618830c2),(145,p 0x175cb4a05a4e29262241482c518828c2),(869,p 0xbae525025271e314824418820c2)] [])
theorem t21660_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,7,8,0,0,5] [] [] t21660 = true := by
  decide +kernel
def t21659 : CertTree := (.dual 10002 [(238,p 0x175d72d0716830941442083c718838c2),(714,p 0x5d754941c4a0c24418820c2),(358,p 0x5d74c841c420c24418820c2),(476,p 0x2a4a52),(2143,p 0x5294)] [])
theorem t21659_ok : checkTreeNode 12 85 9 [1,2,0,4,8,6,7,0,0,0,5] [] [] t21659 = true := by
  decide +kernel
def t21658 : CertTree := (.dual 48 [(2,p 0x175d72d071283111ca40c51852882942),(1,p 0x5d75c941c420c3c62902946),(2,p 0x2ebae420e21061e3148),(3,p 0x175d121071a2948),(1,p 0x16a508420294a)] [])
theorem t21658_ok : checkTreeNode 12 85 9 [1,2,8,4,0,6,7,0,0,0,5] [] [] t21658 = true := by
  decide +kernel
def t21657 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t21657_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,7,0,0,0,5] [8] [] t21657 = true := by
  decide +kernel
def t10482 : CertTree := (.branch false t21693 [(2,t21694),(4,t21695),(5,t21696),(7,t21697),(8,t21698)])
theorem t10482_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,6,0,0,7,5] [] [] t10482 = true := by
  dsimp only [t10482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21693_ok,t21694_ok,t21695_ok,t21696_ok,t21697_ok,t21698_ok]
  decide +kernel
def t10481 : CertTree := (.branch false t21687 [(2,t21688),(4,t21689),(5,t21690),(7,t21691),(9,t21692)])
theorem t10481_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,6,0,7,0,5] [] [] t10481 = true := by
  dsimp only [t10481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21687_ok,t21688_ok,t21689_ok,t21690_ok,t21691_ok,t21692_ok]
  decide +kernel
def t10480 : CertTree := (.dual 10000 [(667,p 0x2eb96940a49c9a239482c518828c2),(666,p 0x2eb94940949c89e314824418820c2)] [])
theorem t10480_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,6,7,0,0,5] [] [] t10480 = true := by
  decide +kernel
def t10479 : CertTree := (.branch false t21681 [(2,t21682),(4,t21683),(7,t21684),(8,t21685),(9,t21686)])
theorem t10479_ok : checkTreeNode 12 85 8 [1,2,0,4,0,7,6,0,0,0,5] [] [] t10479 = true := by
  dsimp only [t10479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21681_ok,t21682_ok,t21683_ok,t21684_ok,t21685_ok,t21686_ok]
  decide +kernel
def t10478 : CertTree := (.dual 9 [(1,p 0x2ebae520e44831439882c518828c2),(1,p 0x5494a4318c)] [])
theorem t10478_ok : checkTreeNode 12 85 8 [1,2,0,4,7,0,6,0,0,0,5] [] [] t10478 = true := by
  decide +kernel
def t10477 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t10477_ok : checkTreeNode 12 85 8 [1,2,7,4,0,0,6,0,0,0,5] [] [] t10477 = true := by
  decide +kernel
def t10476 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t10476_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,6,0,0,0,5] [7] [] t10476 = true := by
  decide +kernel
def t10475 : CertTree := (.branch false t21675 [(2,t21676),(4,t21677),(6,t21678),(7,t21679),(8,t21680)])
theorem t10475_ok : checkTreeNode 12 85 8 [1,2,0,4,0,6,0,0,0,7,5] [] [] t10475 = true := by
  dsimp only [t10475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21675_ok,t21676_ok,t21677_ok,t21678_ok,t21679_ok,t21680_ok]
  decide +kernel
def t10474 : CertTree := (.branch false t21669 [(2,t21670),(4,t21671),(6,t21672),(7,t21673),(9,t21674)])
theorem t10474_ok : checkTreeNode 12 85 8 [1,2,0,4,0,6,0,0,7,0,5] [] [] t10474 = true := by
  dsimp only [t10474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21669_ok,t21670_ok,t21671_ok,t21672_ok,t21673_ok,t21674_ok]
  decide +kernel
def t10473 : CertTree := (.branch false t21663 [(2,t21664),(4,t21665),(6,t21666),(8,t21667),(9,t21668)])
theorem t10473_ok : checkTreeNode 12 85 8 [1,2,0,4,0,6,0,7,0,0,5] [] [] t10473 = true := by
  dsimp only [t10473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21663_ok,t21664_ok,t21665_ok,t21666_ok,t21667_ok,t21668_ok]
  decide +kernel
def t10472 : CertTree := (.branch false t21657 [(2,t21658),(4,t21659),(7,t21660),(8,t21661),(9,t21662)])
theorem t10472_ok : checkTreeNode 12 85 8 [1,2,0,4,0,6,7,0,0,0,5] [] [] t10472 = true := by
  dsimp only [t10472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21657_ok,t21658_ok,t21659_ok,t21660_ok,t21661_ok,t21662_ok]
  decide +kernel
def t10471 : CertTree := (.dual 9997 [(833,p 0x2ebaea92730839441c834618830c2),(834,p 0xaa64210),(1666,p 0x2a4a52)] [])
theorem t10471_ok : checkTreeNode 12 85 8 [1,2,0,4,7,6,0,0,0,0,5] [] [] t10471 = true := by
  decide +kernel
def t10470 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t10470_ok : checkTreeNode 12 85 8 [1,2,7,4,0,6,0,0,0,0,5] [] [] t10470 = true := by
  decide +kernel
def t10469 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t10469_ok : checkTreeNode 12 85 8 [1,2,0,4,0,6,0,0,0,0,5] [7] [] t10469 = true := by
  decide +kernel
def t4272 : CertTree := (.branch false t10476 [(2,t10477),(4,t10478),(5,t10479),(7,t10480),(8,t10481),(9,t10482)])
theorem t4272_ok : checkTreeNode 12 85 7 [1,2,0,4,0,0,6,0,0,0,5] [] [] t4272 = true := by
  dsimp only [t4272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10476_ok,t10477_ok,t10478_ok,t10479_ok,t10480_ok,t10481_ok,t10482_ok]
  decide +kernel
def t4271 : CertTree := (.branch false t10469 [(2,t10470),(4,t10471),(6,t10472),(7,t10473),(8,t10474),(9,t10475)])
theorem t4271_ok : checkTreeNode 12 85 7 [1,2,0,4,0,6,0,0,0,0,5] [] [] t4271 = true := by
  dsimp only [t4271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10469_ok,t10470_ok,t10471_ok,t10472_ok,t10473_ok,t10474_ok,t10475_ok]
  decide +kernel
end Pure12L85
